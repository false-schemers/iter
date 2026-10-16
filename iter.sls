;; R6RS library (iter), for Chez Scheme.
(library (iter)
  (export
    iter iter*
    define-iter-driver-clause define-iter-control-clause define-iter-collector-clause
    enumerating unfolding collecting folding
    for while until finish-if
    in-list in-lists in-unfold in-vector in-vector-reverse
    in-string in-string-reverse in-port in-file in-generator
    in-progression in-iota in-range up-from down-from
    collect collect-reverse collect-append collect-append-reverse collect-vector
    collect-string
    collect-sum collect-product collect-min collect-max
    collect-any? collect-or collect-every? collect-and collect-first collect-last
    collect-fold collect-accumulator
    when unless begin let else =>
  )
  (import (rnrs))
  (begin
    ;; syntax-error analog for R6RS (R7RS provides syntax-error itself). It takes a message
    ;; and any number of offending forms; expansion fails with a syntax violation that carries
    ;; them. The transformer is the only part that is not syntax-rules, and it runs only at
    ;; expansion time.
    (define-syntax syntax-error
      (syntax-rules ()
        ((_ msg)
         (let-syntax ((report (lambda (x) (syntax-violation #f msg #f))))
           (report)))
        ((_ msg form)
         (let-syntax ((report (lambda (x) (syntax-violation #f msg (quote form)))))
           (report)))
        ((_ msg form1 form2 ...)
         (let-syntax ((report (lambda (x) (syntax-violation #f msg (quote (form1 form2 ...))))))
           (report)))))

    ; Internal errors report their message and offending forms.
    (define-syntax %syntax-error
      (syntax-rules ()
        ((_ . args) (syntax-error . args))))

;TODO: make range iterators use var as loop variable
;TODO: have sample definitions of -ing collectors with filtering 
;(in a separate file with separate tests?)
;DONE: implement WHEN/UNLESS functionality, as in iter
;DONE: make iterate* / iter* with last clause treated specially
;TODO: use collect-xxx as standalone macros for eager comprehensions
;TODO: add prog* and PROG* clauses to be used in iter{ate}* and comprehensions

; trivially optimized variant of 'let-values', limited to proper list of variables
(define-syntax %indep
  (syntax-rules (values)
    ((%indep (((v ...) x) ...) . forms)
     (%indep 0 () (((v ...) x) ...) . forms))
    ((%indep 0 () () form) form)
    ((%indep 0 () () . forms) (let () . forms))
    ; All-single-value bindings are exactly a let, so skip the temporaries.
    ((%indep 0 (((v) x) ...) () . forms) (let ((v x) ...) . forms))
    ((%indep 0 ((aa x) . b*) () . forms)
     (%indep 1 () () x () aa b* . forms))
    ; simplify and normalize trivial bindings
    ((%indep 0 (b ...) ((() (values)) . b*) . forms)
     (%indep 0 (b ...) b* . forms))
    ((%indep 0 (b ...) (((v ...) (values x ...)) . b*) . forms)
     (%indep 0 (b ... ((v) x) ...) b* . forms))
    ((%indep 0 (b ...) (((v ...) x) . b*) . forms)
     (%indep 0 (b ... ((v ...) x)) b* . forms))
    ; generate temporaries to go from parallel to nested
    ((%indep 1 (new-b ...) new-aa x map-b* () () . forms)
     (%indep 2 (new-b ... (new-aa x)) (let map-b* . forms)))
    ((%indep 1 (new-b ...) new-aa old-x map-b* () ((aa x) . b*) . forms)
     (%indep 1 (new-b ... (new-aa old-x)) () x map-b* aa b* . forms))
    ((%indep 1 new-b* (new-a ...) x (map-b ...) (a . aa) b* . forms)
     (%indep 1 new-b* (new-a ... tmp-a) x (map-b ... (a tmp-a)) aa b* . forms))
    ((%indep 1 new-b* (new-a ...) x (map-b ...) a b* . forms) 
     (%indep 1 new-b* (new-a ... . tmp-a) x (map-b ... (a tmp-a)) () b* . forms))
    ; expand nested scopes
    ((%indep 2 () form) form)
    ((%indep 2 () . forms) (let () . forms))
    ((%indep 2 (((a) x) . b*) . forms) 
     (let ((a x)) (%indep 2 b* . forms)))
    ((%indep 2 ((aa x) . b*) . forms) ; cwv is the last resort
     (call-with-values (lambda () x) (lambda aa (%indep 2 b* . forms))))))

;(define-syntax %indep let-values)

; trivially optimized variant of 'or', limited to conditional position in 'if'
(define-syntax %or
  (syntax-rules ()
    ((%or) #f) ((%or x) x)
    ((%or #f x ...) (%or x ...))
    ((%or x ... #f) (%or x ...))
    ((%or x y ...) (if x #t (%or y ...)))))

;(define-syntax %or or)

; check that v1 and v2 are the same in free-id? sense
; FIXME: make separate cases if v2 is _ or ... in case someone uses them as var names
(define-syntax %if-same-id
  (syntax-rules ()
    ((_ v1 v2 kt kf)
     (let-syntax 
       ((ck (syntax-rules (v2) 
         ((_ v2) kt) ((_ x) kf)))) 
       (ck v1)))))

; merge two sets of step bindings removing duplicates (second set's steps win)
; step label names are taken from bb1, not bb2 -- bb1 labels have the colors we need! 
; Note: step bindings are assymetrical: bb1 has 1 expression and 1 var list, bb2 has 0 or 1 expressions
; FIXME: neither set of labels can contain ... or _ identifiers
(define-syntax %steps-merge
  (syntax-rules () ; (_ bb1 bb2 k . a*) ==> (k bb1&2 . a*)
    ((%steps-merge 1 () bb2 k rbb . a*) (k rbb . a*))
    ((%steps-merge 1 ((v s l) . bb) bb2 k rbb . a*)
     (%steps-merge 2 v s l bb bb2 bb2 k rbb . a*))
    ((%steps-merge 2 v s l bb () bb2 k rbb . a*)
     (%steps-merge 1 bb bb2 k ((l s) . rbb) . a*))
    ((%steps-merge 2 v s l bb ((nv ns) . nbb) bb2 k rbb . a*)
     (%if-same-id v nv 
       (%steps-merge 1 bb bb2 k ((l ns) . rbb) . a*)
       (%steps-merge 2 v s l bb nbb bb2 k rbb . a*)))
    ((%steps-merge 2 v s l bb ((nv) . nbb) bb2 k rbb . a*)
     (%if-same-id v nv 
       (%steps-merge 1 bb bb2 k rbb . a*) ; skip
       (%steps-merge 2 v s l bb nbb bb2 k rbb . a*)))
    ((%steps-merge bb1 bb2 k . a*)
     (%steps-merge 1 bb1 bb2 k () . a*))))

; take step labels from ll, and replace steps in bb with identity for labels following ones in ll
; FIXME: neither set of labels can contain ... or _ identifiers
(define-syntax %steps<=
  (syntax-rules () ; (_ bb ll k . a*) ==> (k rbb . a*)
    ((%steps<= 1 () ll k rbb . a*) (k rbb . a*))
    ((%steps<= 1 ((v s l) . bb) ((_ _ _ _ (nv ns) _) . ll) k rbb . a*)
     (%if-same-id v nv
       (%steps<= 1 bb ll k ((l s) . rbb) . a*)
       (%syntax-error "internal: label mismatch" v nv)))
    ((%steps<= 1 ((v s l) . bb) () k rbb . a*)
     (%steps<= 1 bb () k rbb . a*))
    ((%steps<= bb ll k . a*)
     (%steps<= 1 bb ll k () . a*))))

; take step [label step] from ll, and replace all other steps in bb with identity
; FIXME: neither set of labels can contain ... or _ identifiers
(define-syntax %steps=
  (syntax-rules () ; (_ bb ll k . a*) ==> (k rbb . a*)
    ((%steps= 1 () ll k rbb . a*) (k rbb . a*))
    ((%steps= 1 ((v s l) . bb) (nv ns) k rbb . a*)
     (%if-same-id v nv
       (%steps= 1 bb (nv ns) k ((l ns) . rbb) . a*)
       (%steps= 1 bb (nv ns) k rbb . a*)))
    ((%steps= bb ll k . a*)
     (%steps= 1 bb ll k () . a*))))

; take last step exp from lx, and keep all other steps with defaults
; FIXME: neither set of labels can contain ... or _ identifiers
(define-syntax %steps-replace-last
  (syntax-rules () ; (_ bb lx k . a*) ==> (k rbb . a*)
    ((%steps-replace-last 1 ((v s l)) lx k rbb . a*) 
     (k ((l lx) . rbb) . a*))
    ((%steps-replace-last 1 ((v s l) . bb) lx k rbb . a*)
     (%steps-replace-last 1 bb lx k ((l s) . rbb) . a*))
    ((%steps-replace-last bb lx k . a*)
     (%steps-replace-last 1 bb lx k () . a*))))

; define a macro named mname that expands into an application of lname to
; the list of vars with bindings in the given order, possibly overridden
; by the new macro's explicit arguments (a binding list)
(define-syntax %let-loop-form
  (syntax-rules ()
    ((_ ((mname (lname lvars (sname sexpr svars) ...))) . body)
     (let-syntax
       ((mname
         (syntax-rules (<= = =>)
           ((_ <= skeleton)
            (%steps<= ((sname sexpr svars) ...) skeleton
              %indep (lname . lvars)))
           ((_ = (override-sname override-sexpr))
            (%steps= ((sname sexpr svars) ...) (override-sname override-sexpr)
              %indep (lname . lvars)))
           ((_ => override-sexpr)
            (%steps-replace-last ((sname sexpr svars) ...) override-sexpr
              %indep (lname . lvars)))
           ((_ (override-sname . override-sexpr?) (... ...))
            (%steps-merge ((sname sexpr svars) ...) ((override-sname . override-sexpr?) (... ...))
              %indep (lname . lvars))))))
       . body))))

; Each identifier captured here is bound to a variable transformer that raises a
; syntax violation naming the identifier. The message is specific, unlike the
; generic 'failed to match' error that a syntax-rules capture gives.
(define-syntax capture-ids-references
  (lambda (x)
    (syntax-case x ()
      [(_ (x ...) body) #'(capture-ids-references 1 (x ...) () body)]
      [(_ 1 () (id ...) body)
       (with-syntax 
          ([(transformer ...)
            (map (lambda (identifier)
                    #`(make-variable-transformer
                        (lambda (x) (syntax-violation '#,identifier "inaccessible bound id" x))))
                  #'(id ...))])
          #'(let-syntax ([id transformer] ...) body))]
      [(_ 1 (()        . mx) ids body) #'(capture-ids-references 1       mx        ids  body)]
      [(_ 1 ((xh . xt) . mx) ids body) #'(capture-ids-references 1 (xt . mx) (xh . ids) body)]
      [(_ 1 (xa        . mx) ids body) #'(capture-ids-references 1       mx  (xa . ids) body)])))


; Collector initializers (state and outer) are evaluated once, before the loop, so each must be
; a variable, a constant, a lambda, or a values form of these. 'collecting' wraps every
; collector initializer in %travels, which rejects anything else at expansion time and marks
; it for the skeleton: a wrapped initializer is checked against every name the iteration
; binds, so that outside bindings of the same names cannot be seen through it. Driver
; initializers are not wrapped and keep let-like behavior.
(define-syntax %travels
  (syntax-rules (quote lambda values)
    ((_ ()) (syntax-error "expression must be a variable, a constant, or a lambda" ()))
    ((_ (quote d)) (quote d))
    ((_ (lambda . r)) (lambda . r))
    ((_ (values e ...)) (values (%travels e) ...))
    ((_ (f . a)) (syntax-error "expression must be a variable, a constant, or a lambda" (f . a)))
    ((_ x) x)))

(define-syntax %scope-init
  (syntax-rules (%travels)
    ((_ ids (%travels e)) (%capture-each ids (%travels e)))
    ((_ ids e) e)))

; Like %indep, but each binding's expression is first passed through %scope-init.
(define-syntax %scope-bindings
  (syntax-rules ()
    ((_ ids () (b ...) . forms) (%indep (b ...) . forms))
    ((_ ids (((v ...) x) . more) (b ...) . forms)
     (%scope-bindings ids more (b ... ((v ...) (%scope-init ids x))) . forms))))

(define-syntax iter-skeleton
  (syntax-rules ()
    ((iter-skeleton <name> <clauses> <result> <conds> <repeat>)
     (iter-skeleton 1 () <clauses> <name> <clauses> <result> <conds> <repeat>))
    ; Stage 1 collects the loop variables of every clause; everything else travels
    ; along untouched.
    ((iter-skeleton 1 (<lv> ...)
       ((<outer> ((<lvar> ...) <lexpr>) <test> <inner> <step> <exit>) . <more-clauses>)
       . rest)
     (iter-skeleton 1 (<lv> ... <lvar> ...) <more-clauses> . rest))
    ((iter-skeleton 1 <lvars> ()
       <name> ((((<ovar> ...) <oexpr>) ((<lvar> ...) <lexpr>) <texpr> 
                ((<ivar> ...) <iexpr>) (<sname> <sexpr>) ((<evar> ...) <eexpr>)) ...)
       <result> (<cond-clause> ...) <repeat>)
     (%scope-bindings ((<ovar> ...) ... (<lvar> ...) ... (<ivar> ...) ... (<evar> ...) ... <name>) (((<ovar> ...) <oexpr>) ...) () ; all <outer>s
       (define (tmp . <lvars>) ; all <lvar>s from all <init>s
         (capture-ids-references ((<evar> ...) ... (<ivar> ...) ... <name>) 
           (if (%or <texpr> ...) ; all test expressions from all <test>s
               (%indep (((<evar> ...) <eexpr>) ...) ; all <exit>s
                 <result>)
               (%indep (((<ivar> ...) <iexpr>) ...) ; all <inner>s
                 (%let-loop-form ((<name> (tmp <lvars> (<sname> <sexpr> (<lvar> ...)) ...)))
                   (cond <cond-clause> ...  
                         (else <repeat>)))))))
       (%scope-bindings ((<ovar> ...) ... (<lvar> ...) ... (<ivar> ...) ... (<evar> ...) ... <name>) (((<lvar> ...) <lexpr>) ...) () ; all <init>s
         (tmp . <lvars>))))))

; 'iterate' is a wrapper around 'iter-skeleton', providing syntactic abstraction on top of 
; iter-skeleton clauses; it's most primitive clause is 'iterating' (see below)

; '%as-ncc' is a special aux syntax keyword NOT exported by the library;
; macros that want to work as named control clauses should recognize it as a literal 
; in first position; define-named-control-clause macro below handles it behind the scene
; NB: if a regular expression is accidentally used as a clause, it will produce an error
; TODO: use the same system-dependent tricks as in 'capture-ids-references' to improve messages
; generated when %as-ncc is used free (most likely not in a head position in macro use) 
(define-syntax %as-ncc
  (syntax-rules ()
    ((_ . args) (%syntax-error "internal iteration marker used directly"))))

; Unrestricted engine entry: iter* builds its nest out of these.  At phase #f the
; clause order that iter enforces is not enforced.
(define-syntax iterate
  (syntax-rules (=>)
    ((iterate name ((cname . cargs) ...) => res body ...)
     (%iterate #f ((cname . cargs) ...)
       name () () res (let () body ...)))))

; (%iterate PHASE CLAUSES NAME SKELETON CONDS RESULT BODY): the phase and the
; clause list lead, so that a rule which only rewrites a clause hands the whole
; accumulated skeleton on as one tail.  SKELETON is one list of per-clause
; (outer loop test inner step exit) tuples, in the shape iter-skeleton wants.
(define-syntax %iterate
  (syntax-rules (when unless cond begin let iter %group-members)
    ; Keep the unadorned Scheme conditionals as iteration controls: they are not
    ; clause macros, so hand their test to the skipping primitive here.
    ((%iterate phase ((when exp) . clauses) name k c . res-body)
     (skipping %as-ncc ((not exp)) %iterate-next phase name k c clauses . res-body))
    ((%iterate phase ((unless exp) . clauses) name k c . res-body)
     (skipping %as-ncc (exp) %iterate-next phase name k c clauses . res-body))
    ((%iterate phase ((cond . cargs) . clauses) . rest)
     (%syntax-error "cond is not an iter clause; use (finish-if test) or (finish-if test expr)"))
    ; An iter clause is one driver, whatever its members do: each member is processed by
    ; the ordinary clause protocol, in order, and %group-members then checks that the
    ; member left the phase at driver level. Unrestricted iterate (iter*, phase #f) runs
    ; the members at phase 1 and restores #f at the end of the group.
    ((%iterate #f ((iter m0 m ...) . clauses) . rest)
     (%iterate 1 (m0 (%group-members #f (m ...)) . clauses) . rest))
    ((%iterate phase ((iter) . clauses) . rest)
     (%syntax-error "an iter clause needs one or more driver clauses"))
    ((%iterate phase ((iter m0 m ...) . clauses) . rest)
     (%iterate phase (m0 (%group-members 1 (m ...)) . clauses) . rest))
    ; After each member, the phase must be driver level. A control or collector member
    ; leaves it at 2 or 3, which is an error. At the end, the group restores its phase.
    ((%iterate 1 ((%group-members R ()) . clauses) . rest)
     (%iterate R clauses . rest))
    ((%iterate 1 ((%group-members R (m0 m ...)) . clauses) . rest)
     (%iterate 1 (m0 (%group-members R (m ...)) . clauses) . rest))
    ((%iterate phase ((%group-members R ms) . clauses) . rest)
     (%syntax-error "an iter clause accepts only driver clauses"))
    ; A begin control runs its expressions for effect, then continues. Its skip test
    ; (begin expr ... #f) is never true, so it is a skipping control that never skips.
    ((%iterate phase ((begin expr ...) . clauses) name k c . res-body)
     (skipping %as-ncc ((begin expr ... #f)) %iterate-next phase
       name k c clauses . res-body))
    ; A let clause is not a driver, so it is not a member of an iter group.
    ((%iterate phase ((let . args) (%group-members R ms) . clauses) . rest)
     (%syntax-error "an iter clause accepts only driver clauses"))
    ; Otherwise the let clause belongs to iter* only.  Every position an iter*
    ; allows one in is handled by iter* itself or by %iter*-next, so reaching
    ; here means the form is an iter.
    ((%iterate phase ((let . args) . clauses) . rest)
     (%syntax-error "let clause is valid only in iter*"))
    ; Delegate to the clause macro, carrying the phase through the protocol.
    ((%iterate phase ((cname arg ...) . clauses) name k c . res-body)
     (cname %as-ncc (arg ...) %iterate-next phase name k c clauses . res-body))
    ; When the clause list is exhausted, validate the selected form's phase, and
    ; hand the skeleton over in the shape iter-skeleton wants it.
    ((%iterate phase () name k c result body)
     (%iterate-final phase name k result c body))))

; The phase the clauses left behind decides whether the form is complete.
(define-syntax %iterate-final
  (syntax-rules ()
    ; Unrestricted internal use, and the ordinary comprehension: one or more
    ; drivers, then controls, then the terminal collector.
    ((%iterate-final #f . rest) (iter-skeleton . rest))
    ((%iterate-final 3 . rest) (iter-skeleton . rest))
    ((%iterate-final 0 . rest)
     (%syntax-error "iter requires at least one driver clause"))
    ((%iterate-final 1 . rest)
     (%syntax-error "iter comprehension requires a terminal collector"))
    ((%iterate-final 2 . rest)
     (%syntax-error "iter comprehension requires a terminal collector"))
    ((_ . args)
     (%syntax-error "invalid iter clause order"))))

; iterate-next adds what the clause macro answered to the running skeleton
(define-syntax %iterate-next
  (syntax-rules ()
    ((%iterate-next phase no nl nt ni ns ne (nc ...) name (k ...) (c ...)
                    clauses . res-body)
     (%iterate phase clauses name (k ... (no nl nt ni ns ne)) (c ... nc ...)
       . res-body))))

; 'iter' is a flat (clause block is spliced into the form) version of 'iterate'

(define-syntax iter
  (syntax-rules (=> begin iter let for enumerating unfolding when unless)
    ; Anonymous strict iteration.
    ((iter (cname . cargs) . more)
     (iter 1 () (cname . cargs) . more))
    ; A trailing begin is the begin collector: it is shorthand for collect-last with
    ; an eof-object default, so the form returns the last value, or the eof object.
    ((iter 1 (clause ...) (begin))
     (%syntax-error "begin collector requires at least one expression"))
    ((iter 1 (clause ...) (begin expr1 expr2 ...))
     (iter 1 (clause ...) (collect-last (begin expr1 expr2 ...) (eof-object))))
    ; An iter clause is a driver, so it cannot be the final collector.
    ((iter 1 (clause ...) (iter . args))
     (%syntax-error "an iter clause is a driver and cannot be the final clause"))
    ; Nor is a let clause a collector, and iter has no let clause at all.
    ((iter 1 (clause ...) (let . args))
     (%syntax-error "let clause is valid only in iter*"))
    ; A clause that is a driver by construction cannot be the collector either,
    ; and saying so beats the report from treating it as one -- forgetting the
    ; collector is the likeliest way to arrive here.
    ; A filtering control in the final position is the likeliest sign of a
    ; forgotten collector, and when and unless are not clause macros that
    ; could report it themselves.
    ((iter 1 (clause ...) (when . args))
     (%syntax-error "a control clause cannot be the final clause; end with a collector clause"))
    ((iter 1 (clause ...) (unless . args))
     (%syntax-error "a control clause cannot be the final clause; end with a collector clause"))
    ((iter 1 (clause ...) (for . args))
     (%syntax-error "a for clause is a driver and cannot be the final clause; end with a collector clause"))
    ((iter 1 (clause ...) (enumerating . args))
     (%syntax-error "an enumerating clause is a driver and cannot be the final clause; end with a collector clause"))
    ((iter 1 (clause ...) (unfolding . args))
     (%syntax-error "an unfolding clause is a driver and cannot be the final clause; end with a collector clause"))
    ; An ordinary iter form is a comprehension; its final clause is the collector.
    ((iter 1 (clause ...) (last-cname . last-cargs))
     (%iterate 0 (clause ... (for res last-cname . last-cargs))
       loop () () res (let () (loop))))
    ; There is no => result form: iter results come from a collector or a trailing begin.
    ((iter 1 (clause ...) => . rest)
     (%syntax-error "iter has no => form; end with a collector or a trailing begin"))
    ((iter 1 (clause ...) (cname . cargs) . more)
     (iter 1 (clause ... (cname . cargs)) . more))))

; let's start with the 'iterating' clause that gives access to complete loop functionality, with
; some reasonable sugar to make its direct use possible. In particular, allow single vars in 
; place of var lists

; Internal skeleton assembler. It normalizes the full clause description and
; appends its fields to the running iteration skeleton. Phase classification is
; performed by the driver/collector entry macros below, not by this helper.
(define-syntax iterating
  (syntax-rules (%as-ncc)
    ; Canonical fields -- every variable position is already a list -- go straight
    ; to the continuation.  This is the path the built-in clauses take.
    ((iterating %as-ncc ((ovar ...) oinit (var ...) init test (ivar ...) iinit
                         sname step (evar ...) einit)
                next phase . rest)
     (next phase ((ovar ...) oinit) ((var ...) init) test ((ivar ...) iinit)
           (sname step) ((evar ...) einit) () . rest))
    ; Otherwise an identifier stands for a list of one, position by position.
    ((iterating %as-ncc fields . rest)
     (iterating 1 () fields . rest))
    ((iterating 1 () ((ovar ...) oinit vars init test ivars iinit sname step evars einit) . rest)
     (iterating 2 ((ovar ...) oinit) (vars init test ivars iinit sname step evars einit) . rest))
    ((iterating 1 () (ovar oinit vars init test ivars iinit sname step evars einit) . rest)
     (iterating 2 ((ovar) oinit) (vars init test ivars iinit sname step evars einit) . rest))
    ((iterating 2 (ovars oinit) ((var ...) init test ivars iinit sname step evars einit) . rest)
     (iterating 3 (ovars oinit (var ...) init test) (ivars iinit sname step evars einit) . rest))
    ((iterating 2 (ovars oinit) (var init test ivars iinit sname step evars einit) . rest)
     (iterating 3 (ovars oinit (var) init test) (ivars iinit sname step evars einit) . rest))
    ((iterating 3 (ovars oinit vars init test) ((ivar ...) iinit sname step evars einit) . rest)
     (iterating 4 (ovars oinit vars init test (ivar ...) iinit sname step) (evars einit) . rest))
    ((iterating 3 (ovars oinit vars init test) (ivar iinit sname step evars einit) . rest)
     (iterating 4 (ovars oinit vars init test (ivar) iinit sname step) (evars einit) . rest))
    ((iterating 4 (ovars oinit vars init test ivars iinit sname step) ((evar ...) einit) . rest)
     (iterating 5 (ovars oinit vars init test ivars iinit sname step (evar ...) einit) . rest))
    ((iterating 4 (ovars oinit vars init test ivars iinit sname step) (evar einit) . rest)
     (iterating 5 (ovars oinit vars init test ivars iinit sname step (evar) einit) . rest))
    ((iterating 5 (ovars oinit vars init test ivars iinit sname step evars einit) next phase . rest)
     (next phase (ovars oinit) (vars init) test (ivars iinit) (sname step) (evars einit) () . rest))))

; Driver gate used by enumerators and by the built-in file enumerator, whose
; normal-exit cleanup needs the full internal skeleton form.
(define-syntax %drivering
  (syntax-rules (%as-ncc)
    ((%drivering %as-ncc fields next phase . rest)
     (%drivering phase fields next . rest))
    ((%drivering #f fields next . rest)
     (iterating %as-ncc fields next #f . rest))
    ((%drivering 0 fields next . rest)
     (iterating %as-ncc fields next 1 . rest))
    ((%drivering 1 fields next . rest)
     (iterating %as-ncc fields next 1 . rest))
    ((_ 2 . rest)
     (%syntax-error "driver clause cannot follow a control clause"))
    ((_ 3 . rest)
     (%syntax-error "driver clause cannot follow a collector"))
    ((_ . rest)
     (%syntax-error "invalid driver clause phase"))))

; General multi-state driver, with no normal-exit result fields.
(define-syntax enumerating
  (syntax-rules (%as-ncc)
    ((enumerating %as-ncc (ovars oinit vars init test ivars iinit step)
                  next phase . rest)
     (%drivering %as-ncc
       (ovars oinit vars init test ivars iinit driver-step step () (values))
       next phase . rest))))

; Public one-state unfolding clause. In state-as-item form, the initializer
; returns seed, stop predicate, and successor; the state itself is yielded. In
; mapped form it returns seed, stop predicate, mapper, and successor. The
; predicate is tested before each item, and the successor computes the next
; seed. Full 'enumerating' remains available for multi-state cases.
(define-syntax unfolding
  (syntax-rules (%as-ncc)
    ;; State-as-item variant: init returns seed, stop predicate, successor.
    ((unfolding %as-ncc ((state) init) . rest)
     (%drivering %as-ncc
       ((seed* p* g*) init
        (state) seed*
        (p* state)
        () (values)
        driver-step (g* state)
        () (values))
       . rest))
    ;; Mapped variant: init returns seed, stop predicate, mapper, successor.
    ((unfolding %as-ncc ((item state) init) . rest)
     (%drivering %as-ncc
       ((seed* p* f* g*) init
        (state) seed*
        (p* state)
        (item) (f* state)
        driver-step (g* state)
        () (values))
       . rest))))

; Simplification of 'iterating' for collector clauses
(define-syntax %collecting-iterating
  (syntax-rules (%as-ncc)
    ((%collecting-iterating %as-ncc fields next phase . rest)
     (%collecting-iterating phase fields next . rest))
    ((%collecting-iterating #f fields next . rest)
     (iterating %as-ncc fields next #f . rest))
    ((%collecting-iterating 1 fields next . rest)
     (iterating %as-ncc fields next 3 . rest))
    ((%collecting-iterating 2 fields next . rest)
     (iterating %as-ncc fields next 3 . rest))
    ((_ 0 . rest)
     (%syntax-error "collector requires a preceding driver"))
    ((_ 3 . rest)
     (%syntax-error "collector cannot follow a collector"))
    ((_ . rest)
     (%syntax-error "invalid collector clause phase"))))

; EXPERIMENT: collecting is the terminal collector. Its result binder comes first and
; is parenthesized, as 'for' inserts it. The step label is generated by the macro.
; Fields: (result) vars init update result-expression. The result expression is
; evaluated at exit, with the state in scope; the result binder is bound to its value.
(define-syntax collecting
  (syntax-rules (%as-ncc)
    ; ((result) vars init update result-expr)
    ((collecting %as-ncc ((result) vars init update result-expr) next phase . rest)
     (%collecting-iterating %as-ncc
       (() (values) vars (%travels init) #f () (values) step-tag update (result) result-expr)
       next phase . rest))
    ; ((result) vars init stop update result-expr): stop is tested before each item,
    ; and a true value ends the loop before the item is evaluated again.
    ((collecting %as-ncc ((result) vars init stop update result-expr) next phase . rest)
     (%collecting-iterating %as-ncc
       (() (values) vars (%travels init) stop () (values) step-tag update (result) result-expr)
       next phase . rest))
    ; ((result) (ovars oinit) vars init stop update result-expr): outer state is bound
    ; once, outside the loop, before the state; its initializer cannot see iteration values.
    ((collecting %as-ncc ((result) (ovars oinit) vars init stop update result-expr)
                 next phase . rest)
     (%collecting-iterating %as-ncc
       (ovars (%travels oinit) vars (%travels init) stop () (values) step-tag update (result) result-expr)
       next phase . rest))))

; Public simplification of 'collecting': return the final value of one accumulator.
; The sname argument is accepted for compatibility but no longer used; the step
; label is generated.
(define-syntax folding
  (syntax-rules (%as-ncc)
    ((folding %as-ncc ((result) state init step) . rest)
     (collecting %as-ncc ((result) state init step state) . rest))))


; A control clause keeps the iteration at control level: in a strict iter form it
; advances 1 -> 2 and remains at 2; in unrestricted internal use it preserves the
; #f phase. The three primitives below share this gate, which hands the clause's
; own emitter the new phase.
(define-syntax %control-phase
  (syntax-rules () ; (_ phase emit form next . rest)
    ((_ #f emit form next . rest) (emit form next #f . rest))
    ((_ 1 emit form next . rest) (emit form next 2 . rest))
    ((_ 2 emit form next . rest) (emit form next 2 . rest))
    ((_ 0 emit form next . rest)
     (%syntax-error "a control clause must follow a driver clause"))
    ((_ 3 emit form next . rest)
     (%syntax-error "a control clause cannot follow the collector"))
    ((_ . rest)
     (%syntax-error "invalid control clause phase"))))

; Filtering control: the current pass is abandoned and every driver above steps.
(define-syntax skipping
  (syntax-rules (%as-ncc)
    ((skipping %as-ncc (exp) next #f name () . rest)
     (%syntax-error "a control clause must follow a driver clause"))
    ((skipping %as-ncc (exp) next phase . rest)
     (%control-phase phase %skipping-emit (exp) next . rest))))

(define-syntax %skipping-emit
  (syntax-rules ()
    ((%skipping-emit (exp) next phase name k . rest)
     (next phase
           (() (values))               ;+ outer bindings
           (() (values))               ;+ loop variable bindings
           #f                          ;+ break test
           (() (values))               ;+ inner bindings
           (dummy (values))            ;+ default step
           (() (values))               ;+ exit bindings
           ((exp (name <= k)))         ;+ cond clauses
           name k . rest))
    ((_ . args) (%syntax-error "in iter*, a control clause must be one of the built-in controls"))))

; Early return with a value of its own: the cond clause it adds is taken as is.
(define-syntax breaking
  (syntax-rules (%as-ncc)
    ((breaking %as-ncc (cexp rexp) next phase . rest)
     (%control-phase phase %breaking-emit (cexp rexp) next . rest))
    ((_ . x) (%syntax-error "breaking: invalid use" '(_ . x)))))

(define-syntax %breaking-emit
  (syntax-rules ()
    ((%breaking-emit (cexp rexp) next phase . rest)
     (next phase
           (() (values))
           (() (values))
           #f
           (() (values))
           (dummy (values))
           (() (values))
           ((cexp rexp))
           . rest))))

; Normal completion: a hidden state variable is set, so the loop re-enters and
; the test above the item bindings ends the traversal through the exit fields.
(define-syntax terminating
  (syntax-rules (%as-ncc)
    ((terminating %as-ncc (exp) next phase . rest)
     (%control-phase phase %terminating-emit (exp) next . rest))
    ((_ . x) (%syntax-error "terminating: invalid use" '(_ . x)))))

(define-syntax %terminating-emit
  (syntax-rules ()
    ((%terminating-emit (exp) next phase name . rest)
     (next phase
           (() (values))               ;+ outer bindings
           ((stop?) #f)                ;+ loop variable bindings
           stop?                       ;+ break test
           (() (values))               ;+ inner bindings
           (stop? #f)                  ;+ default step
           (() (values))               ;+ exit bindings
           ((exp (name = (stop? #t)))) ;+ cond clauses
           name . rest))))

; Clause rewriting macros, hiding the internal machinery
; NB: since we have faked when and unless, pretending they are real clause names,
; we need to keep the illusion here to pretend derived clauses may expand into them

(define-syntax %unfake-cn
  (syntax-rules (when unless begin iter %iterate-next %iter*-rewrite %iter*-gather-next)
    ; The iter* walkers recognize clauses by name, so hand them the rewritten
    ; clause instead of expanding it through the field protocol.
    ((_ cn as tpls %iter*-rewrite phase . rest)
     (%iter*-rewrite (cn . tpls) . rest))
    ((_ cn as tpls %iter*-gather-next phase . rest)
     (%iter*-gather-next (cn . tpls) . rest))
    ; An iter group is a clause of %iterate, not a clause macro of its own.
    ((_ iter as ms %iterate-next phase name k c clauses . res-body)
     (%iterate phase ((iter . ms) . clauses) name k c . res-body))
    ((_ when as (exp) next . rest) (skipping as ((not exp)) next . rest))
    ((_ unless as (exp) next . rest) (skipping as (exp) next . rest))
    ((_ begin as (exp ...) next . rest) (skipping as ((begin exp ... #f)) next . rest))
    ((_ cn as tpls next . rest) (cn as tpls next . rest))))

(define-syntax define-named-control-clause
  (syntax-rules (else =>)
    ((_ cname (l ...) ((* . args) (cn . tpls)) ... (else => sname))
     (define-syntax cname
       (syntax-rules (%as-ncc l ...)
         ((_ %as-ncc args next . rest) (%unfake-cn cn %as-ncc tpls next . rest))
         ...
         ((_ %as-ncc . more)
          (%syntax-error "invalid use of iteration clause" cname))
         ((_ . more) (sname . more)))))
    ((_ cname (l ...) ((* . args) (cn . tpls)) ...)
     (define-syntax cname
       (syntax-rules (%as-ncc l ...)
         ((_ %as-ncc args next . rest) (%unfake-cn cn %as-ncc tpls next . rest))
         ...
         ((_ %as-ncc . more)
          (%syntax-error "invalid use of iteration clause" cname))
         ((_ . more)
          (%syntax-error "iteration clause used outside an iteration form" cname)))))))

; basic clauses

(define-named-control-clause while ()
  ; iter version with access to inner vars
  ((_ expr) (terminating (not expr))))

(define-named-control-clause until ()
  ; iter version with access to inner vars
  ((_ expr) (terminating expr)))

; Whole-form normal completion; iter* handles its global scope separately.
(define-named-control-clause finish-if ()
  ((_ expr) (terminating expr))
  ((_ expr result) (breaking expr result)))

; The 'for' clause is pure syntax sugar, delegating the expansion to the embedded clause macro
; after sticking in vars in parenthesized form at first position. It supports both 
; foof-loop style (for v (in-xxx . args)) and flat iter style (for v in-xxx . args)

(define-named-control-clause for ()
  ; foof-loop nested style (with var list)
  ((_ (var ...) (in-macro-name source ...))
   (in-macro-name (var ...) source ...))
  ((_ var (in-macro-name source ...)) 
   (in-macro-name (var) source ...))
  ; CL iterate style (flat)
  ((_ (var ...) in-macro-name source ...)
   (in-macro-name (var ...) source ...))
  ((_ var in-macro-name source ...)
   (in-macro-name (var) source ...)))

; Simple scanners

; A general public driver with the same seed/p/f/g decomposition as an unfold.
; Unlike unfold-right, it streams values in seed-generation order.
(define-named-control-clause in-unfold ()
  ((in-unfold (item) p f g seed)
   (in-unfold (item state) p f g seed))
  ((in-unfold (item state) p f g seed)
   (unfolding (item state) (values seed p f g))))

(define-named-control-clause in-list ()
  ((in-list (var) lst . more)
   (in-list (var l) lst . more))
  ((in-list (var l) lst)
   (unfolding (var l)
     (let ((seed lst))
       (values seed
               (lambda (l) (not (pair? l)))
               car
               cdr))))) ; l is the unfold seed

(define-named-control-clause in-lists ()
  ((in-lists (var) . more)
   (in-lists (var ll) . more))
  ((in-lists (var ll) lol)
   (unfolding (var ll)
     (let ((seed lol))
       (values seed
               (lambda (ll)
                 (let lp ((ls ll)) ; an inlined ANY
                   (and (pair? ls) (if (null? (car ls)) #t (lp (cdr ls))))))
               (lambda (ll) (map car ll))
               (lambda (ll) (map cdr ll)))))))

(define-named-control-clause in-vector ()
  ((in-vector (var) vec . more)
   (in-vector (var i) vec . more))
  ((in-vector (var i) vec)
   (in-vector (var i) vec 0))
  ((in-vector (var i) vec from)
   (in-vector (var i) vec from #f))
  ((in-vector (var i) vec from to)
   (unfolding (var i)
     (let* ((v vec)
            (e (or to (vector-length v)))
            (seed from))
       (values seed
               (lambda (i) (>= i e))
               (lambda (i) (vector-ref v i))
               (lambda (i) (+ i 1)))))))

(define-named-control-clause in-vector-reverse ()
  ((in-vector-reverse (var) vec . more)
   (in-vector-reverse (var i) vec . more))
  ((in-vector-reverse (var i) vec)
   (in-vector-reverse (var i) vec 0))
  ((in-vector-reverse (var i) vec from)
   (in-vector-reverse (var i) vec from #f))
  ((in-vector-reverse (var i) vec from to)
   (unfolding (var i)
     (let* ((v vec)
            (f from)
            (seed (- (or to (vector-length v)) 1)))
       (values seed
               (lambda (i) (< i f))
               (lambda (i) (vector-ref v i))
               (lambda (i) (- i 1)))))))

(define-named-control-clause in-string ()
  ((in-string (var) str . more)
   (in-string (var i) str . more))
  ((in-string (var i) str)
   (in-string (var i) str 0))
  ((in-string (var i) str from)
   (in-string (var i) str from #f))
  ((in-string (var i) str from to)
   (unfolding (var i)
     (let* ((s str)
            (e (or to (string-length s)))
            (seed from))
       (values seed
               (lambda (i) (>= i e))
               (lambda (i) (string-ref s i))
               (lambda (i) (+ i 1)))))))

(define-named-control-clause in-string-reverse ()
  ((in-string-reverse (var) str . more)
   (in-string-reverse (var i) str . more))
  ((in-string-reverse (var i) str)
   (in-string-reverse (var i) str 0))
  ((in-string-reverse (var i) str from)
   (in-string-reverse (var i) str from #f))
  ((in-string-reverse (var i) str from to)
   (unfolding (var i)
     (let* ((s str)
            (f from)
            (seed (- (or to (string-length s)) 1)))
       (values seed
               (lambda (i) (< i f))
               (lambda (i) (string-ref s i))
               (lambda (i) (- i 1)))))))

(define-named-control-clause in-port ()
  ((in-port (var) . more)
   (in-port (var la) . more)) ; foof-loop exposes port
  ((in-port (var la))
   (in-port (var la) (current-input-port)))
  ((in-port (var la) port)
   (in-port (var la) port read)) ; foof-loop had read-char as default
  ((in-port (var la) port reader)
   (in-port (var la) port reader eof-object?))
  ((in-port (var la) port reader eof?)
   (unfolding (var la)
     (let* ((port* port)
            (reader* reader)
            (eof-pred eof?)
            (seed (reader* port*)))
       (values seed
               eof-pred
               (lambda (datum) datum)
               (lambda (datum) (reader* port*)))))))

(define-named-control-clause in-file ()
  ((in-file (var) . more)
   (in-file (var la) . more)) ; foof-loop exposes port
  ((in-file (var la) file)
   (in-file (var la) file read)) ; foof-loop had read-char as default
  ((in-file (var la) file reader)
   (in-file (var la) file reader eof-object?))
  ((in-file (var la) file reader eof?)
   (%drivering 
     (p r e?) (let ((port (open-input-file file))) (values port reader eof?))
     (la) (r p)
     (e? la) 
     (var) la
     la (r p) ; NB: la is used as a step tag
     (dummy) (close-input-port p))))

; SRFI 158-style generators are zero-argument procedures that return an
; end-of-file object when exhausted.  The generator and EOF predicate are
; evaluated once, and the current value is stored in the loop state.
(define-named-control-clause in-generator ()
  ((in-generator (var) . more)
   (in-generator (var value) . more))
  ((in-generator (var value) generator)
   (in-generator (var value) generator eof-object?))
  ((in-generator (var value) generator eof?)
   (unfolding (var value)
     (let* ((source* generator)
            (eof-pred eof?)
            (seed (source*)))
       (values seed
               eof-pred
               (lambda (value) value)
               (lambda (value) (source*)))))))

;in-input-string *    

(define-named-control-clause in-progression ()
  ((in-progression () arg . more)
   (in-progression (var) arg . more))
  ((in-progression (var) arg . more)
   (in-progression (var n) arg . more))
  ((in-progression (var n) from succ by)
   (unfolding (var n)
     (let* ((successor succ)
            (increment by)
            (seed from))
       (values seed
               (lambda (n) #f)
               (lambda (n) n)
               (lambda (n) (successor n increment))))))
  ((in-progression (var n) from succ by pred)
   (unfolding (var n)
     (let* ((successor succ)
            (increment by)
            (continue? pred)
            (seed from))
       (values seed
               (lambda (n) (not (continue? n)))
               (lambda (n) n)
               (lambda (n) (successor n increment))))))
  ((in-progression (var n) from succ by cmp lim)
   (unfolding (var n)
     (let* ((successor succ)
            (increment by)
            (compare? cmp)
            (limit lim)
            (seed from))
       (values seed
               (lambda (n) (not (compare? n limit)))
               (lambda (n) n)
               (lambda (n) (successor n increment)))))))

(define-named-control-clause in-iota ()
  ((in-iota () . more)
   (in-iota (var) . more))
  ((in-iota (var) . more)
   (in-iota (var n) . more))
  ((in-iota (var n) count)
   (in-iota (var n) count 0))
  ((in-iota (var n) count start)
   (in-iota (var n) count start 1))
  ((in-iota (var n) count start step)
   (enumerating
     (s c) (values step count)
     (n i) (values start 0)
     (>= i c)
     (var) n
     (values (+ n s) (+  i 1)))))

(define-named-control-clause in-range ()
  ((in-range () . more)
   (in-range (var) . more))
  ((in-range (var) . more)
   (in-range (var n) . more))
  ((in-range (var n) start)
   (in-range (var n) start +inf.0))
  ((in-range (var n) start end)
   (in-range (var n) start end 1))
  ((in-range (var n) start end step)
   (unfolding (var n)
     (let* ((increment step)
            (last (- end increment))
            (seed start))
       (values seed
               (lambda (n) (> n last))
               (lambda (n) n)
               (lambda (n) (+ n increment)))))))

(define-named-control-clause up-from () ; foof-loop
  ((up-from () . more)
   (up-from (var) . more))
  ((up-from (var))
   (up-from (var) 0))
  ((up-from (var) from)
   (up-from (var) from +inf.0))
  ((up-from (var) from to)
   (up-from (var) from to 1))
  ((up-from (var) from to by)
   (unfolding (var)
     (let* ((limit to)
            (increment by)
            (seed from))
       (values seed
               (lambda (n) (>= n limit))
               (lambda (n) (+ n increment)))))))

(define-named-control-clause down-from () ; foof-loop
  ((down-from () . more)
   (down-from (var) . more))
  ((down-from (var))
   (down-from (var) 0))
  ((down-from (var) from)
   (down-from (var) from -inf.0))
  ((down-from (var) from to)
   (down-from (var) from to 1))
  ((down-from (var) from to by)
   (unfolding (var)
     (let* ((limit to)
            (increment by)
            (seed (- from increment)))
       (values seed
               (lambda (n) (< n limit))
               (lambda (n) (- n increment)))))))

; TODO: first-then unlimited scanner generating x y y y ... from x and y 

; simple collectors

(define-named-control-clause collect ()
  ((collect (var) elt)
   (collecting (var)
     (l) '()
     (cons elt l)
     (reverse l))))

(define-named-control-clause collect-reverse ()
  ((collect-reverse (var) elt)
   (collecting (var)
     (l) '()
     (cons elt l)
     l)))

(define (append-reverse rev tail)
  (if (null? rev) tail (append-reverse (cdr rev) (cons (car rev) tail))))

(define-named-control-clause collect-append ()
  ((collect-append (var) elt)
   (collecting (var)
     (l) '()
     (append-reverse elt l)
     (reverse l))))

(define-named-control-clause collect-append-reverse ()
  ((collect-append-reverse (var) elt)
   (collecting (var)
     (l) '()
     (append-reverse elt l)
     l)))

(define-named-control-clause collect-vector ()
  ((collect-vector (var) elt)
   (collecting (var)
     (l) '()
     (cons elt l)
     (list->vector (reverse l)))))


; collect-string sends each element to a string port. The default writer is
; display; a writer given as the second argument is called as (writer element port).
(define-named-control-clause collect-string ()
  ((collect-string (var) elt)
   (collect-string (var) elt display))
  ((collect-string (var) elt writer)
   (collecting (var)
     (p) #f
     (let ((q (or p (call-with-values open-string-output-port cons))))
       (writer elt (car q))
       q)
     (if p ((cdr p)) ""))))

(define-named-control-clause collect-sum ()
  ((collect-sum (var) elt)
   (collecting (var)
     (n) 0
     (+ elt n)
     n)))

(define-named-control-clause collect-product ()
  ((collect-product (var) elt)
   (collecting (var)
     (n) 1
     (* elt n)
     n)))

(define-named-control-clause collect-min ()
  ((collect-min (var) elt)
   (collecting (var)
     (n) +inf.0
     (if (eqv? n +inf.0) elt (min elt n))
     n)))

(define-named-control-clause collect-max ()
  ((collect-max (var) elt)
   (collecting (var)
     (n) -inf.0
     (if (eqv? n -inf.0) elt (max elt n))
     n)))

; Scalar collectors.  The result/state identifier is accepted explicitly so
; internal iterate forms can override it, as with the other collectors below.
;
; The boolean/value collectors use a loop test to stop evaluating their item
; expression as soon as the answer is determined.  collect-first and
; collect-last take an explicit empty-input default.  collect-and uses the
; empty-conjunction identity #t. collect-fold is the user-level counterpart
; to folding and follows the SRFI-1 fold argument order: (kons item accumulator).

(define-named-control-clause collect-any? ()
  ((collect-any? (var) elt)
   (collecting (var)
     (found?) #f
     found?
     (if elt #t #f)
     found?)))

(define-named-control-clause collect-or ()
  ((collect-or (var) elt)
   (collecting (var)
     (result) #f
     result
     (or result elt)
     result)))

(define-named-control-clause collect-every? ()
  ((collect-every? (var) elt)
   (collecting (var)
     (all?) #t
     (not all?)
     (if (and all? elt) #t #f)
     all?)))

(define-named-control-clause collect-and ()
  ((collect-and (var) elt)
   (collecting (var)
     (result) #t
     (not result)
     (and result elt)
     result)))

(define-named-control-clause collect-first ()
  ((collect-first (var) elt default)
   (collecting (var)
     (state) #f
     (pair? state)
     (cons #t elt)
     (if (pair? state) (cdr state) default))))

(define-named-control-clause collect-last ()
  ((collect-last (var) elt default)
   (collecting (var)
     (state) #f
     (cons #t elt)
     (if (pair? state) (cdr state) default))))

(define-named-control-clause collect-fold ()
  ((collect-fold (var) kons seed elt)
   (collecting (var)
     (acc) seed
     #f
     (kons elt acc)
     acc)))

; Invoke an SRFI 158-style accumulator for each item, then send the R7RS EOF
; object once on loop exit and use the accumulator's returned final state.
(define-named-control-clause collect-accumulator ()
  ((collect-accumulator (var) accumulator elt)
   (collecting (var)
     ((sink) (values accumulator))
     (step-state) #f
     #f
     (begin (sink elt) step-state)
     (sink (eof-object)))))

; collect-fold3



; foof-loop collecting clauses have built-in filtering mechanism that we don't need, but here
; they are anyway:

; averaging
; oring
; anding

(define-syntax iter*
  (syntax-rules (begin iter let for enumerating unfolding when unless)
    ; An iter* needs at least one driver clause and a collector clause, so
    ; the empty form is a syntax error rather than an unspecified value.
    ((iter*) (%syntax-error "iter* requires a driver clause and a collector clause"))
    ; A clause that is a driver by construction cannot be the collector, and
    ; saying so beats the report from treating it as one -- forgetting the
    ; collector is the likeliest way to arrive here.  These come before the
    ; one-clause rule below, which hands a lone clause to iter.
    ((iter* clause ... (when . args))
     (%syntax-error "a control clause cannot be the final clause; end with a collector clause"))
    ((iter* clause ... (unless . args))
     (%syntax-error "a control clause cannot be the final clause; end with a collector clause"))
    ((iter* clause ... (for . args))
     (%syntax-error "a for clause is a driver and cannot be the final clause; end with a collector clause"))
    ((iter* clause ... (enumerating . args))
     (%syntax-error "an enumerating clause is a driver and cannot be the final clause; end with a collector clause"))
    ((iter* clause ... (unfolding . args))
     (%syntax-error "an unfolding clause is a driver and cannot be the final clause; end with a collector clause"))
    ; one let clause and nothing else: no driver and no collector
    ((iter* (let . args))
     (%syntax-error "iter* requires a driver clause and a collector clause"))
    ((iter* clause) (iter clause))
    ; A trailing begin is the begin collector, exactly as in iter.
    ((iter* clause0 clause ... (begin))
     (%syntax-error "begin collector requires at least one expression"))
    ((iter* clause0 clause ... (begin expr1 expr2 ...))
     (iter* clause0 clause ... (collect-last (begin expr1 expr2 ...) (eof-object))))
    ((iter* clause0 clause ... (iter . args))
     (%syntax-error "an iter clause is a driver and cannot be the final clause"))
    ; A let clause may appear in any other position of an iter*, but the final
    ; clause is the collector's place.
    ((iter* clause0 clause ... (let . args))
     (%syntax-error "a let clause cannot be the final clause; end with a collector clause"))
    ; A let clause ahead of the first driver binds nothing that iterates, so it
    ; is lifted out of the form altogether.  The names it binds are then as
    ; external as any others -- usable in the collector's initializers, which
    ; the names bound inside the nest are not -- and nothing below has to know
    ; about it.  Lifting one at a time nests them, so a later one sees an
    ; earlier one, which is the clause order iter* promises anyway.
    ((iter* (let (var init) (var2 init2) ...) clause . clauses)
     (let ((var init) (var2 init2) ...) (iter* clause . clauses)))
    ((iter* (let var init) clause . clauses)
     (let ((var init)) (iter* clause . clauses)))
    ((iter* clause0 clause ... (last-cname . last-cargs)) 
     ; last clause is abbreviated, so we have to add a fresh return variable evar
     (last-cname %as-ncc ((evar) . last-cargs) %iter* #f (clause0 clause ...)))))

; An iter clause is one driver at its position in iter*. The generic clause
; path lowers it by splicing its drivers into one iterate call, so they advance
; together at one nesting level.
; Capture the names one at a time, so that a name bound twice (iter* shadows, as let* does)
; does not produce a duplicate binding in the capture.
(define-syntax %capture-each
  (syntax-rules ()
    ((_ () e) e)
    ((_ (id id* ...) e) (capture-ids-references (id) (%capture-each (id* ...) e)))))

; iter* protocol. The collector is expanded first and hands over its fields, together
; with the driver clauses it follows. Its state and outer initializers run once, before the
; nest of drivers starts, so they must be checked against every name the drivers bind, not
; only the first driver's. %iter* therefore expands each driver clause once, only to collect
; the names it binds (%iter*-gather), and then builds the nest (%iter*-build).
(define-syntax %iter*
  (syntax-rules (values)
    ((%iter* #f ((ov ...) oinit) ((vr ...) init) test (() (values)) (sname step)
             ((evar) einit) () (clause . clauses))
     (%iter*-gather ((clause . clauses))
       (ov ... vr ... evar sname)
       (clause . clauses)
       (((ov ...) oinit) ((vr ...) init) test (sname step) ((evar) einit))))
    ((_ . args)
     (%syntax-error "the final clause of an iter* form must be a collector clause"))))

; Walk the driver clauses, collecting names. The clause lists still to visit lead, so
; that a clause which binds nothing passes the names, the original clauses and the
; collector's fields along as one tail. REM is a list of clause lists: a driver's
; continuation pushes its own remaining clauses onto it, and an iter group pushes its
; members, so no list is ever spliced. Controls bind nothing, except let.
(define-syntax %iter*-gather
  (syntax-rules (while until finish-if when unless cond begin let iter)
    ((_ () . rest) (%iter*-build . rest))
    ((_ (() . ls) . rest) (%iter*-gather ls . rest))
    ((_ (((while . x) . cs) . ls) . rest) (%iter*-gather (cs . ls) . rest))
    ((_ (((until . x) . cs) . ls) . rest) (%iter*-gather (cs . ls) . rest))
    ((_ (((finish-if . x) . cs) . ls) . rest) (%iter*-gather (cs . ls) . rest))
    ((_ (((when . x) . cs) . ls) . rest) (%iter*-gather (cs . ls) . rest))
    ((_ (((unless . x) . cs) . ls) . rest) (%iter*-gather (cs . ls) . rest))
    ((_ (((cond . x) . cs) . ls) . rest) (%iter*-gather (cs . ls) . rest))
    ((_ (((begin . x) . cs) . ls) . rest) (%iter*-gather (cs . ls) . rest))
    ((_ (((let (var init) (var2 init2) ...) . cs) . ls) (n ...) . rest)
     (%iter*-gather (cs . ls) (n ... var var2 ...) . rest))
    ((_ (((let var init) . cs) . ls) (n ...) . rest)
     (%iter*-gather (cs . ls) (n ... var) . rest))
    ; An iter group contributes its members as drivers, before the rest.
    ((_ (((iter . ms) . cs) . ls) . rest) (%iter*-gather (ms cs . ls) . rest))
    ((_ (((cname arg ...) . cs) . ls) . rest)
     (cname %as-ncc (arg ...) %iter*-gather-next #f (cs . ls) . rest))
    ((_ ((clause . cs) . ls) . rest)
     (%syntax-error "not an iter* clause" clause))))

; Continuation of a clause expanded for its names only: either the clause it rewrote
; to, which is looked at again, or the fields of a driver, whose names are taken.
(define-syntax %iter*-gather-next
  (syntax-rules ()
    ((_ clause (cs . ls) names orig build)
     (%iter*-gather ((clause . cs) . ls) names orig build))
    ((_ phase ((ov ...) oinit) ((vr ...) init) test ((iv ...) iinit) (sname step)
        ((ev ...) einit) () rem (n ...) orig build)
     (%iter*-gather rem (n ... ov ... vr ... iv ... ev ... sname) orig build))
    ((_ . args)
     (%syntax-error "invalid clause in iter*"))))

; Build the nest. The collector's initializers are checked against all names.
(define-syntax %iter*-build
  (syntax-rules (values)
    ((_ (n ...) (clause . clauses)
        (((ov ...) oinit) ((vr ...) init) test (sname step) ((evar) einit)))
     (iterate loop
       (clause (iterating (ov ...) (%scope-init (n ...) oinit)
                 (vr ...) (%scope-init (n ...) init)
                 test () (values) sname (values vr ...) (evar) einit))
       => evar
       (%iter*-next clauses loop einit einit (vr ...) sname step)))))

; (%iter*-next CLAUSES LOOP EXIT FINISH VARS SNAME STEP): the clauses still to
; nest lead, and each rule names only what its own expansion uses.
(define-syntax %iter*-next
  (syntax-rules (values while until finish-if when unless cond => for begin let iter)
    ((%iter*-next () loop exit finish vars sname step)
     (loop (sname step)))
    ; A termination control exits the current driver. At the outermost level,
    ; EXIT is the collector's result; in a nested driver it resumes the parent.
    ((%iter*-next ((while exp) . clauses) loop exit . rest)
     (if (not exp) exit (%iter*-next clauses loop exit . rest)))
    ((%iter*-next ((until exp) . clauses) loop exit . rest)
     (if exp exit (%iter*-next clauses loop exit . rest)))
    ; FINISH remains the whole-form result expression through every level.
    ((%iter*-next ((finish-if exp) . clauses) loop exit finish . rest)
     (if exp finish (%iter*-next clauses loop exit finish . rest)))
    ; (finish-if test expr) exits the whole form with expr's value, without finalizing the collector.
    ((%iter*-next ((finish-if exp result) . clauses) . rest)
     (if exp result (%iter*-next clauses . rest)))
    ((%iter*-next ((cond . args) . clauses) . rest)
     (%syntax-error "cond is not an iter clause; use (finish-if test) or (finish-if test expr)"))
    ((%iter*-next ((when exp) . clauses) loop . rest)
     (if (not exp) (loop) (%iter*-next clauses loop . rest)))
    ((%iter*-next ((unless exp) . clauses) loop . rest)
     (if exp (loop) (%iter*-next clauses loop . rest)))
    ; Evaluate effect expressions in order, then continue at the next clause.
    ((%iter*-next ((begin expr ...) . clauses) . rest)
     (begin expr ...
       (%iter*-next clauses . rest)))
    ; Flattened let bindings scope over the remaining iter* clauses.
    ((%iter*-next ((let (var init) (var2 init2) ...) . clauses) . rest)
     (let ((var init) (var2 init2) ...)
       (%iter*-next clauses . rest)))
    ((%iter*-next ((let var init) . clauses) . rest)
     (let ((var init))
       (%iter*-next clauses . rest)))
    ((%iter*-next ((let . args) . clauses) . rest)
     (%syntax-error "invalid let clause in iter*"))
    ; An iter group is one driver at this level.
    ((%iter*-next ((iter . ms) . clauses) loop exit finish vars sname step)
     (iterate loop1 ((iter . ms) (iterating () (values) vars (values . vars)
                                   #f () (values) sname1 (values . vars) () (values)))
       ; explicitly rebind the parent's last step w/current vars
       => (loop => (values . vars))
       (%iter*-next clauses loop1 (loop => (values . vars)) finish vars sname1 step)))
    ; Any other clause answers for itself: a clause defined with one of the
    ; define-iter-...-clause forms rewrites to another clause, which comes back
    ; here, and a driver primitive answers with its skeleton fields.
    ((%iter*-next ((cname arg ...) . clauses) . rest)
     (cname %as-ncc (arg ...) %iter*-rewrite #f clauses . rest))
    ((%iter*-next (clause . clauses) . rest)
     (%syntax-error "not an iter* clause" clause))))

; Continuation of a clause expanded by the nesting walk: either the clause it
; rewrote to, which is looked at again, or the fields of a driver, which open a
; new nesting level with the parent's step rebound inside it.
(define-syntax %iter*-rewrite
  (syntax-rules ()
    ((_ clause clauses loop exit finish vars sname step)
     (%iter*-next (clause . clauses) loop exit finish vars sname step))
    ((_ phase o l t i s e c clauses loop exit finish vars sname step)
     (%iterate #f
       ((iterating () (values) vars (values . vars)
          #f () (values) sname1 (values . vars) () (values)))
       loop1 ((o l t i s e)) c
       (loop => (values . vars))
       (let () (%iter*-next clauses loop1 (loop => (values . vars)) finish
                 vars sname1 step))))))

    ;; define-iter-control-clause: public name for define-named-control-clause, used for
    ;; control clauses (they bind nothing and do not collect).
    (define-syntax define-iter-control-clause
      (syntax-rules ()
        ((_ . clauses)
         (define-named-control-clause . clauses))))

    ;; define-iter-driver-clause: public name for defining a driver clause. The literal
    ;; 'for' is recognized by name in rule patterns: (for var in-xxx arg ...),
    ;; (for (var ...) in-xxx arg ...), or either with the enumerator parenthesized, as in
    ;; (for var (in-xxx arg ...)) -- the spellings the 'for' clause accepts. Such a
    ;; pattern is rewritten to the protocol form (in-xxx (var ...) arg ...), which is what
    ;; 'for' itself dispatches to. Templates may use the 'for' form as written, since the
    ;; 'for' clause dispatches them.
    (define-syntax define-iter-driver-clause
      (syntax-rules ()
        ((_ cname (lit ...) . rules)
         (%driver-clause-rules cname (lit ...) () . rules))))

    ; Accumulates the normalized rules in (done ...), then defines the clause.
    (define-syntax %driver-clause-rules
      (syntax-rules (for)
        ((_ cname lits (done ...))
         (define-named-control-clause cname lits done ...))
        ((_ cname lits (done ...) ((for (v ...) (xname . args)) tmpl) . more)
         (%driver-list-rule (cname lits (done ...) . more) xname (v ...) args tmpl))
        ((_ cname lits (done ...) ((for v (xname . args)) tmpl) . more)
         (%driver-atom-rule (cname lits (done ...) . more) xname v args tmpl))
        ((_ cname lits (done ...) ((for (v ...) xname . args) tmpl) . more)
         (%driver-list-rule (cname lits (done ...) . more) xname (v ...) args tmpl))
        ((_ cname lits (done ...) ((for v xname . args) tmpl) . more)
         (%driver-atom-rule (cname lits (done ...) . more) xname v args tmpl))
        ((_ cname lits (done ...) rule . more)
         (%driver-add-rule (cname lits (done ...) . more) rule))))

    ; The rewritten rules are built outside any ellipsis, then added to the accumulator.
    (define-syntax %driver-list-rule
      (syntax-rules ()
        ((_ state xname (v ...) args tmpl)
         (%driver-add-rule state ((xname (v ...) . args) tmpl)))))

    (define-syntax %driver-atom-rule
      (syntax-rules ()
        ((_ state xname v args tmpl)
         (%driver-add-rule state ((xname (v) . args) tmpl)))))

    (define-syntax %driver-add-rule
      (syntax-rules ()
        ((_ (cname lits (done ...) . more) rule)
         (%driver-clause-rules cname lits (done ... rule) . more))))

    ;; define-iter-collector-clause: the expansion is any collector clause, and the
    ;; result binder the surrounding form supplies is inserted in both the pattern and
    ;; the expansion -- the first argument of a collector clause is its binder, which is
    ;; the convention the 'for' clause establishes at a use site.
    (define-syntax define-iter-collector-clause
      (syntax-rules ()
        ((_ name (lit ...) ((cname arg ...) (xname . xargs)) ...)
         (define-named-control-clause name (lit ...)
           ((cname (result) arg ...)
            (xname (result) . xargs)) ...))))
  ))
