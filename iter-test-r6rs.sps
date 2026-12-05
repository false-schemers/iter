#!r6rs
;; R6RS conformance/regression tests for Chez Scheme and Guile.
;; Chez: CHEZSCHEMELIBDIRS=. chezscheme --script iter-test-r6rs.sps
;; Guile 3.0: GUILE_LOAD_PATH=. GUILE_AUTO_COMPILE=0 guile --r6rs -s iter-test-r6rs.sps
(import (rnrs)
        (rnrs eval)
        (rnrs programs)
        (iter))

(define iter-environment (environment '(rnrs) '(iter)))


;; R6RS has neither parameter objects nor flonum->string; the framework needs
;; just enough of both.
(define (make-parameter value)
  (lambda args
    (if (null? args) value (set! value (car args)))))

(define-syntax parameterize
  (syntax-rules ()
    ((_ () body ...) (let () body ...))
    ((_ ((p v)) body ...)
     (let ((param p) (new v))
       (let ((old (param)))
         (dynamic-wind (lambda () (param new))
                       (lambda () body ...)
                       (lambda () (param old))))))))

(define (flonum->string x digits)
  (let* ((scale (expt 10 digits))
         (n (exact (round (* x scale))))
         (whole (quotient n scale))
         (frac (number->string (remainder n scale))))
    (string-append (number->string whole) "."
                   (make-string (- digits (string-length frac)) #\0) frac)))

;; The test framework.
(define *tests-run* 0)
(define *tests-passed* 0)

(define current-test-comparator (make-parameter equal?))

(define-syntax test
  (syntax-rules ()
    ((test name expect expr)
     (test expect expr))
    ((test expect expr)
     (begin
       (set! *tests-run* (+ *tests-run* 1))
       (let ((display-str
              (lambda ()
                (write *tests-run*)
                (display ". ")
                (write 'expr)))
             (res expr))
         (display-str)
         (write-char #\space)
         (display (make-string 10 #\.))
         (cond
          (((current-test-comparator) res expect)
           (set! *tests-passed* (+ *tests-passed* 1))
           (display " [PASS]\n"))
          (else
           (display " [FAIL]\n")
           (display "********** expected ") (write expect)
           (display " but got ") (write res) (newline))))))))

(define-syntax test-assert
  (syntax-rules ()
    ((test-assert expr) 
     (parameterize ((current-test-comparator equal?)) (test #f (not expr))))
    ((test-assert name expr) 
     (parameterize ((current-test-comparator equal?)) (test name #f (not expr))))))

(define-syntax test-error
  (syntax-rules ()
    ((test-error name expr) 
     (test-error expr))
    ((test-error expr) 
     (guard (condition (else (set! *tests-run* (- *tests-run* 1)) (test 'expr 'expr)))
       (test '<fail> expr)))))

(define-syntax test-output
  (syntax-rules ()
    ((test-output str expr ...) 
     (let ([p (open-output-string)])
       (parameterize ([current-output-port p]) expr ...)
       (test str (get-output-string p))))))

(define (test-begin . name)
  #f)

(define (test-end . name)
  (write *tests-passed*)
  (display " out of ")
  (write *tests-run*)
  (display " passed (")
  (if (> *tests-run* 0) (display (flonum->string (* (/ *tests-passed* *tests-run*) 100.0) 2)))
  (display "%)")
  (newline)
  (exit (- *tests-run* *tests-passed*)))

(test-begin "(iter)")

;; The imported base syntax names are re-exported by (iter).
(test #t (cond (#t #t) (else #f)))
(test 'when-form (when #t 'when-form))
(test 'unless-form (unless #f 'unless-form))

;; The two main forms: lockstep passes versus nested traversal.
(test '((a 1) (b 2))
  (iter (for x in-list '(a b c))
        (for y in-list '(1 2))
        (collect (list x y))))
(test '((a 1) (a 2) (b 1) (b 2))
  (iter* (for x in-list '(a b))
         (for y in-list '(1 2))
         (collect (list x y))))

;; iter* sequencing and local bindings: begin effects run in order, and let
;; bindings scope over all following clauses.
(test '((1 2 3) (1 10 2 20 3 30))
  (let ((events '()))
    (let ((items
           (iter* (for x in-list '(1 2 3))
                  (begin
                    (set! events (append events (list x)))
                    (set! events (append events (list (* x 10)))))
                  (collect x))))
      (list items events))))
(test '((1 2 1 3 4) (2 4 3 5 6))
  (iter* (for x in-list '(1 2))
         (let doubled (* x 2))
         (let (low (- doubled 1)))
         (let (near (+ doubled 1)) (far (+ doubled 2)))
         (collect (list x doubled low near far))))
(test '(((1 0) (1 1) (2 0) (2 1)) 2)
  (let ((evaluations 0))
    (let ((items
           (iter* (for x in-list '(1 2))
                  (let row
                    (begin
                      (set! evaluations (+ evaluations 1))
                      x))
                  (for y in-list '(0 1))
                  (collect (list row y)))))
      (list items evaluations))))

(test 2 (iter (for i up-from 0 3) (begin i)))
(test 'finished
  (iter (for i up-from 0 5)
    (begin 'finished)))

;; define-iter-driver-clause defines a driver. The optional else => handler
;; gives a clause a standalone form.
;; The custom clause delegates to in-unfold.
(define-syntax standalone-each-item
  (syntax-rules ()
    ((_ source) source)))
(define-iter-driver-clause each-item ()
  ((each-item (item) source)
   (in-unfold (item)
     (lambda (rest) (not (pair? rest)))
     car
     cdr
     source))
  (else => standalone-each-item))
(define-iter-driver-clause each-item-again ()
  ((each-item-again (item) source)
   (in-list (item) source)))
(define-iter-driver-clause in-stepper ()
  ((in-stepper (n) start limit step)
   (in-unfold (n)
     (lambda (state) (>= state limit))
     (lambda (state) state)
     (lambda (state) (+ state step))
     start)))
(test '(x y)
  (iter (each-item (x) '(x y)) (collect x)))
(test '(x y) (each-item '(x y)))
(test '(4 5)
  (iter (each-item-again (x) '(4 5)) (collect x)))
(test '(1 3 5 7)
  (iter (for n in-stepper 1 8 2) (collect n)))

;; define-iter-driver-clause: the 'for' spelling is recognized in rule patterns, and
;; templates may use it. Both spellings must work.
(define-iter-driver-clause in-stepper-for ()
  ((for n in-stepper-for start limit step)
   (in-stepper (n) start limit step)))
(test '(1 3 5 7)
  (iter (for n in-stepper-for 1 8 2) (collect n)))
(test '(1 3 5 7)
  (iter (in-stepper-for (n) 1 8 2) (collect n)))
(define-iter-driver-clause in-doubled ()
  ((for n in-doubled source)
   (for n in-list (append source source))))
(test '(1 2 1 2)
  (iter (for d in-doubled '(1 2)) (collect d)))
; the 'for' spelling with a variable list, bound by a two-variable driver
(define-iter-driver-clause in-cells ()
  ((for (head rest) in-cells source)
   (in-unfold (head rest)
     (lambda (r) (not (pair? r))) car cdr source)))
(test '(a b)
  (iter (for (h r) in-cells '(a b)) (collect h)))
(test '((a b) (b))
  (iter (for (h r) in-cells '(a b)) (collect r)))
; a rule pattern may spell the for clause with the enumerator parenthesized,
; as a use site may, with one variable or with a variable list
(define-iter-driver-clause in-paren ()
  ((for n (in-paren start limit step))
   (in-stepper (n) start limit step)))
(test '(1 3 5 7) (iter (for n in-paren 1 8 2) (collect n)))
(test '(1 3 5 7) (iter (for n (in-paren 1 8 2)) (collect n)))
(test '(1 3 5 7) (iter (in-paren (n) 1 8 2) (collect n)))
(define-iter-driver-clause in-paren-cells ()
  ((for (head rest) (in-paren-cells source))
   (in-unfold (head rest)
     (lambda (r) (not (pair? r))) car cdr source)))
(test '(a b) (iter (for (h r) in-paren-cells '(a b)) (collect h)))
(test '((a b) (b)) (iter (for (h r) (in-paren-cells '(a b))) (collect r)))
(define-iter-driver-clause in-paren-defaulted ()
  ((for n (in-paren-defaulted limit))     (in-paren-defaulted (n) limit 1))
  ((for (n i) (in-paren-defaulted limit)) (in-paren-defaulted (n i) limit 1))
  ((in-paren-defaulted (n) limit step)    (in-paren-defaulted (n i) limit step))
  ((in-paren-defaulted (n i) limit step)
   (enumerating (bound factor) (values limit step)
                (i) 0 (>= i bound) (n) (* i factor) (+ i 1))))
(test '(0 1 2) (iter (for n in-paren-defaulted 3) (collect n)))
(test '(0 1 2) (iter (for n (in-paren-defaulted 3)) (collect n)))
(test '(0 10 20) (iter (for n in-paren-defaulted 3 10) (collect n)))
(test '((0 0) (1 1) (2 2))
  (iter (for (n i) (in-paren-defaulted 3)) (collect (list n i))))
; define-iter-collector-clause: the expansion may be any collector clause, and the
; result binder is supplied by the surrounding form
(define-iter-collector-clause sum-of-squares ()
  ((sum-of-squares value)
   (collecting total 0 (+ total (* value value)) total)))
(define-iter-collector-clause total-of ()
  ((total-of value) (collecting t 0 (+ t value) t)))
(define-iter-collector-clause gather ()
  ((gather value) (collect value)))
(define-iter-collector-clause gather-fold ()
  ((gather-fold value) (collect-fold cons '() value)))
(define-iter-collector-clause first-of ()
  ((first-of value) (collect-first value 'none)))
(define-iter-collector-clause relay ()
  ((relay value) (gather value)))
(define-iter-collector-clause any-even ()
  ((any-even value)
   (collecting found #f found (if (even? value) #t found) found)))
(test 14 (iter (for x (in-list '(1 2 3))) (sum-of-squares x)))
(test 6 (iter (for x (in-list '(1 2 3))) (total-of x)))
(test '(1 2 3) (iter (for x (in-list '(1 2 3))) (gather x)))
(test '(3 2 1) (iter (for x (in-list '(1 2 3))) (gather-fold x)))
(test 7 (iter (for x (in-list '(7 8))) (first-of x)))
(test 'none (iter (for x (in-list '())) (first-of x)))
(test '(1 2 3) (iter (for x (in-list '(1 2 3))) (relay x)))
(test #t (iter (for x (in-list '(1 3 4 5))) (any-even x)))
(test 25 (iter* (for x (in-list '(1 2))) (for y (in-list '(1 2))) (sum-of-squares (* x y))))
(test 9 (iter* (for x (in-list '(1 2))) (for y (in-list '(1 2))) (total-of (* x y))))
(test '(1 2) (iter* (for x (in-list '(1 2))) (relay x)))
(test '(2 4) (iter (for x (in-list '(1 2 3 4))) (when (even? x)) (gather x)))
(test 3 (iter (for x (in-list '(1 2 3 4))) (while (< x 3)) (total-of x)))
(define-iter-collector-clause or-else () ((or-else default) (else default)))
(define-iter-collector-clause last-of () ((last-of value) (begin value)))
(test 'hit (iter (for x (in-list '(1 2 3))) (finish-if (= x 2) 'hit) (or-else 'none)))
(test 'none (iter (for x (in-list '(1 2 3))) (finish-if (= x 9) 'hit) (or-else 'none)))
(test '(1 b)
  (iter* (for x (in-list '(1 2))) (for y (in-list '(a b)))
         (finish-if (eq? y 'b) (list x y)) (or-else 'none)))
(test 'none
  (iter* (for x (in-list '(1 2))) (for y (in-list '(a b)))
         (finish-if #f 'hit) (or-else 'none)))
(test 30 (iter (for x (in-list '(1 2 3))) (last-of (* x 10))))
(test (eof-object) (iter (for x (in-list '())) (last-of x)))
(test 8 (iter* (for x (in-list '(1 2))) (for y (in-list '(3 4))) (last-of (* x y))))
; define-iter-control-clause: a control binds nothing and only restricts the iteration
(define-iter-control-clause below ()
  ((below e) (while (< e 3))))
(test '(1 2)
  (iter (for x in-list '(1 2 3 4)) (below x) (collect x)))
(test '(a b c)
  (iter (for item in-unfold
             (lambda (rest) (not (pair? rest)))
             car cdr
             '(a b c))
        (collect item)))
(test '(0 1 2 3 4)
  (iter (for n in-unfold
             (lambda (n) (>= n 5))
             (lambda (n) n)
             (lambda (n) (+ n 1))
             0)
        (collect n)))
(test '((0 0) (1 1) (2 2))
  (iter (for (item seed) in-unfold
             (lambda (seed) (>= seed 3))
             (lambda (seed) seed)
             (lambda (seed) (+ seed 1))
             0)
        (collect (list item seed))))
(test '((0 1 2) 4)
  (let ((initializations 0))
    (let ((items
           (iter (for n in-unfold
                      (begin
                        (set! initializations (+ initializations 1))
                        (lambda (n) (>= n 3)))
                      (begin
                        (set! initializations (+ initializations 1))
                        (lambda (n) n))
                      (begin
                        (set! initializations (+ initializations 1))
                        (lambda (n) (+ n 1)))
                      (begin
                        (set! initializations (+ initializations 1))
                        0))
                 (collect n))))
      (list items initializations))))

;; enumerating takes six arguments when there is no outer state to bind
(test '(0 1 2 3)
  (iter (enumerating (n) 0 (>= n 4) (item) n (+ n 1))
        (collect item)))
(test '((10 0) (20 1) (30 2))
  (iter (enumerating (seed) 0
                     (>= seed 3)
                     (item) (* 10 (+ seed 1))
                     (+ seed 1))
        (collect (list item seed))))
;; the value may be the state itself, with no item bindings
(test '(0 1 2 3)
  (iter (enumerating (n) 0 (>= n 4) () (values) (+ n 1))
        (collect n)))

;; Clause-authoring primitives are classified by their public entry primitive:
;; enumerating is a driver, collecting a collector.
(test 2
  (iter (enumerating (n) 0 (>= n 3) () (values) (+ n 1))
    (begin n)))
(test '(0 1 2 3)
  (iter (enumerating () (values)
                     n 0 (>= n 4)
                     item n
                     (+ n 1))
        (collect item)))
(test 6
  (iter (for x (in-list '(1 2 3)))
        (collecting total 0 (+ total x) total)))
(test 0
  (iter (for x (in-list '()))
        (collecting total 0 (+ total x) total)))
(test 2 (iter (for i (up-from 0 3)) (begin i)))
(test 'completed
  (iter (for i (up-from 0))
        (until (>= i 3))
    (begin 'completed)))
(test '(0 1 2 3)
  (iter (enumerating () (values)
                     state 0 #f
                     n state
                     (+ state 1))
        (until (>= n 4))
        (collect n)))
(test '(0 1 2 3)
  (iter (enumerating () (values)
                     state 0 (>= state 4)
                     n state
                     (+ state 1))
        (collect n)))
(test '((0 0) (1 0) (2 1) (3 3))
  (iter (enumerating () (values)
                     (index total) (values 0 0)
                     (>= index 4)
                     (i sum) (values index total)
                     (values (+ index 1) (+ total index)))
        (collect (list i sum))))
(test '((1 0) (1 1) (2 0) (2 1))
  (iter* (for x in-list '(1 2))
         (for y in-iota 2)
         (collect (list x y))))

;; Enumerators.
(test '(a b c)
  (iter (for x (in-list '(a b c))) (collect x)))
(test '((a 1) (b 2))
  (iter (for row in-lists '((a b c) (1 2))) (collect row)))
(test '((b 1) (c 2))
  (iter (for (value index) in-vector '#(a b c) 1 3)
        (collect (list value index))))
(test '((d 3) (c 2) (b 1))
  (iter (for (value index) in-vector-reverse '#(a b c d) 1 4)
        (collect (list value index))))
(test '(#\c #\h #\e)
  (iter (for ch in-string "scheme" 1 4) (collect ch)))
(test '(#\e #\h #\c)
  (iter (for ch in-string-reverse "scheme" 1 4) (collect ch)))
(test '(one 2)
  (let ((port (open-input-string "one 2")))
    (let ((result (iter (for datum in-port port) (collect datum))))
      (close-input-port port)
      result)))

(define test-input-file "iter-test-input.tmp")
(when (file-exists? test-input-file) (delete-file test-input-file))
(call-with-output-file test-input-file
  (lambda (port)
    (write 'alpha port) (newline port)
    (write 'beta port) (newline port)))
(test '(alpha beta)
  (iter (for datum in-file test-input-file) (collect datum)))
;; while and until end an in-file traversal as exhaustion does, so the port is
;; closed: in iter, and at the outer and the nested level of iter*.
;; R6RS has no input-port-open?, but reading from a closed port raises.
(define (port-still-open? p)
  (guard (e (#t #f)) (read p) #t))
(test '((alpha) #f)
  (let ((port #f))
    (let ((r (iter (for datum in-file test-input-file (lambda (p) (set! port p) (read p)))
                   (until (eq? datum 'beta)) (collect datum))))
      (list r (port-still-open? port)))))
(test '((alpha) #f)
  (let ((port #f))
    (let ((r (iter* (for datum in-file test-input-file (lambda (p) (set! port p) (read p)))
                    (until (eq? datum 'beta)) (collect datum))))
      (list r (port-still-open? port)))))
(test '(((x alpha) (y alpha)) (#f #f))
  (let ((ports '()))
    (let ((r (iter* (for a in-list '(x y))
                    (for datum in-file test-input-file
                         (lambda (p) (if (not (memq p ports)) (set! ports (cons p ports))) (read p)))
                    (while (eq? datum 'alpha)) (collect (list a datum)))))
      (list r (map port-still-open? ports)))))
(delete-file test-input-file)

(define (make-list-generator items)
  (let ((remaining items)
        (eof-port (open-input-string "")))
    (let ((eof (read eof-port)))
      (close-input-port eof-port)
      (lambda ()
        (if (null? remaining)
            eof
            (let ((value (car remaining)))
              (set! remaining (cdr remaining))
              value))))))
(test '(red green blue)
  (iter (for value in-generator (make-list-generator '(red green blue)))
        (collect value)))
(test '()
  (iter (for value in-generator (make-list-generator '()))
        (collect value)))

(test '(1 2 3 4)
  (iter (for n in-progression 1 + 1 (lambda (x) (< x 5)))
        (collect n)))
(test '(1 2 3 4)
  (iter (for n in-progression 1 + 1 < 5)
        (collect n)))
(test '(2 4 6)
  (iter (for n in-iota 3 2 2) (collect n)))
(test '(0 3 6)
  (iter (for n in-range 0 10 3) (collect n)))
(test '(2 4 6)
  (iter (for n up-from 2 8 2) (collect n)))
(test '(7 6 5)
  (iter (for n down-from 8 5 1) (collect n)))

;; Shared control forms, including early return through finish-if.
(test '(0 1 2)
  (iter (for i up-from 0) (while (< i 3)) (collect i)))
(test '(0 1 2)
  (iter (for i up-from 0) (until (>= i 3)) (collect i)))
(test '(1 3)
  (iter (for i in-iota 5) (when (odd? i)) (collect i)))
(test '(1 3)
  (iter (for i in-iota 5) (unless (even? i)) (collect i)))
(test 'early
  (iter (for i in-iota 5)
        (finish-if (= i 3) 'early)
        (collect i)))
(test '(found green)
  (iter (for item in-list '(#f green later))
        (finish-if item (list 'found item))
        (collect item)))
(test 'early-star
  (iter* (for i in-list '(1 2 3))
         (finish-if (= i 2) 'early-star)
         (collect i)))
(test '(found green)
  (iter* (for item in-list '(#f green later))
         (finish-if item (list 'found item))
         (collect item)))

;; The iter*-only parallel group zips its members at their nesting level.
(test '((0 5) (1 6) (2 7))
  (iter* (iter (for i up-from 0 3)
                      (for j up-from 5 8))
         (collect (list i j))))
(test '((a 1) (b 2))
  (iter* (iter (for x in-list '(a b c))
                      (for y in-list '(1 2)))
         (collect (list x y))))
;; A control after the group filters each pass of the group before entering
;; its nested clauses; the next pass is processed afterward.
(test '((1 6 0) (1 6 1) (3 8 0) (3 8 1))
  (iter* (iter (for i up-from 0 4)
                      (for j up-from 5 9))
         (when (odd? i))
         (for k up-from 0 2)
         (collect (list i j k))))

;; Termination is local to the current iter* driver. Stopping an inner driver
;; resumes its enclosing driver; the binding that triggers termination is not
;; passed to the remaining clauses.
(test '((a 0) (a 1) (b 0) (b 1))
  (iter* (for a in-list '(a b))
         (for j in-list '(0 1 2 3))
         (while (< j 2))
         (collect (list a j))))
(test '((a 0) (a 1) (b 0) (b 1))
  (iter* (for a in-list '(a b))
         (for j in-list '(0 1 2 3))
         (until (= j 2))
         (collect (list a j))))
;; A root-level termination has no enclosing driver to resume.
(test '(0 1)
  (iter* (for j in-list '(0 1 2 3))
         (while (< j 2))
         (collect j)))
;; A control before a later nested driver still exits the driver whose remaining
;; clauses contain it, then resumes that driver's parent.
(test '((a 0 u) (a 0 v) (b 0 u) (b 0 v))
  (iter* (for a in-list '(a b))
         (for j in-list '(0 1 2))
         (until (= j 1))
         (for label in-list '(u v))
         (collect (list a j label))))
;; A control after a parallel group terminates just the group, allowing the
;; enclosing list driver to continue with its next value.
(test '((x 0 5) (x 1 6) (y 0 5) (y 1 6))
  (iter* (for a in-list '(x y))
         (iter (for i up-from 0 4)
                      (for j up-from 5 9))
         (while (< i 2))
         (collect (list a i j))))
(test 'early-parallel
  (iter* (iter (for i up-from 0 4)
                      (for j up-from 5 9))
         (finish-if (= i 2) 'early-parallel)
         (collect (list i j))))
(test '((x 0 5) (x 1 6) (y 0 5) (y 1 6))
  (iter* (for a in-list '(x y))
         (iter (for i up-from 0 2)
                      (for j up-from 5 7))
         (collect (list a i j))))

;; Local exits preserve state through three levels, including empty prefixes.
(test '((a 1 0) (a 2 0) (a 2 1) (b 1 0) (b 2 0) (b 2 1))
  (iter* (for a in-list '(a b))
         (for n in-list '(0 1 2))
         (for j up-from 0)
         (until (>= j n))
         (collect (list a n j))))
(test '()
  (iter* (for a in-list '(a b))
         (for j up-from 0)
         (while #f)
         (collect (list a j))))
(test '(0 1)
  (iter* (for j up-from 0)
         (until (= j 2))
         (collect j)))
;; Filters, effects and flattened bindings do not introduce a driver level.
(test '(((a 1) (b 1)) (0 1 2 0 1 2))
  (let ((seen '()))
    (let ((result
           (iter* (for a in-list '(a b))
                  (for j in-list '(0 1 2 3))
                  (begin (set! seen (cons j seen)))
                  (let limit 2)
                  (while (< j limit))
                  (when (odd? j))
                  (collect (list a j)))))
      (list result (reverse seen)))))
(test '((a 1) (a 3) (b 1) (b 3))
  (iter* (for a in-list '(a b))
         (for j in-list '(0 1 2 3))
         (when (odd? j))
         (until (= j 2))
         (collect (list a j))))
(test 'nested-return
  (iter* (for a in-list '(a b))
         (for j up-from 0)
         (finish-if (= j 1) 'nested-return)
         (collect (list a j))))
(test '((a 0 5) (b 0 5))
  (iter* (for a in-list '(a b))
         (iter (for j up-from 0) (for k up-from 5))
         (until (= j 1))
         (collect (list a j k))))
;; Collector finalization happens once, not at local exits.
(test '(3 1)
  (let ((finalizations 0))
    (let ((result
           (iter* (for n in-list '(1 2))
                  (for j up-from 0)
                  (until (>= j n))
                  (collecting total 0
                    (+ total 1)
                    (begin (set! finalizations (+ finalizations 1)) total)))))
      (list result finalizations))))

;; finish-if ends the whole form with its normal result, not just a driver.
(test '(0 1 2)
  (iter (for i up-from 0) (finish-if (= i 3)) (collect i)))
(test 2
  (iter (for i up-from 0) (finish-if (= i 3)) (begin i)))
(test '((x 0) (x 1))
  (iter* (for a in-list '(x y))
         (for i up-from 0)
         (finish-if (= i 2))
         (collect (list a i))))
(test '((x 0 5) (x 1 6))
  (iter* (for a in-list '(x y))
         (iter (for i up-from 0) (for j up-from 5))
         (finish-if (= i 2))
         (collect (list a i j))))
(test '()
  (iter* (for i up-from 0) (finish-if #t) (collect i)))
(test '(0 1 2)
  (iter* (for i in-iota 3) (finish-if #f) (collect i)))
;; Local exits must not replace the global finish expression.
(test '((x 0 0) (x 1 0))
  (iter* (for a in-list '(x y))
         (for i up-from 0)
         (finish-if (= i 2))
         (for j up-from 0)
         (until (= j 1))
         (collect (list a i j))))
;; Test once per reached candidate; finalization once; no later forms on success.
(test '(2 3 2 1)
  (let ((tests 0) (later-forms 0) (finals 0))
    (let ((result
           (iter* (for a in-list '(x y))
                  (for i up-from 0)
                  (let stop? (= i 2))
                  (finish-if (begin (set! tests (+ tests 1)) stop?))
                  (begin (set! later-forms (+ later-forms 1)))
                  (collecting n 0 (+ n 1)
                    (begin (set! finals (+ finals 1)) n)))))
      (list result tests later-forms finals))))
(test '((x 1) (x 3) (y 1) (y 3))
  (iter* (for a in-list '(x y))
         (for i in-iota 4)
         (when (odd? i))
         (finish-if (= i 2))
         (collect (list a i))))

;; begin collector: a trailing begin is shorthand for collect-last with an eof
;; default, so it returns the last value, or the eof object if nothing arrives.
(test 4 (iter (for i up-from 0 5) (begin i)))
(test (eof-object) (iter (for x in-list '()) (begin x)))
(test '(2 (1 2))
  (let ((seen '()))
    (let ((result (iter (for i in-list '(1 2)) (begin (set! seen (cons i seen)) i))))
      (list result (reverse seen)))))
(test 1 (iter (for i up-from 0) (while (< i 2)) (begin i)))
(test 3 (iter (for i in-iota 4) (when (odd? i)) (begin i)))
(test 'early (iter (for i in-iota 5) (finish-if (= i 3) 'early) (begin i)))
(test '(x 3) (iter (for i up-from 0) (finish-if (> i 2) (list 'x i)) (collect i)))
(test '(a 1) (iter* (for a in-list '(a b)) (for j up-from 0) (finish-if (= j 1) (list a j)) (collect (list a j))))
(test 1 (iter* (for a in-list '(x y)) (for j in-list '(0 1)) (begin j)))
(test (eof-object) (iter* (for a in-list '()) (for j up-from 0) (begin j)))
(test 6 (iter* (for j in-list '(1 2)) (begin (* j 3))))
;; A begin control is an effect clause in iter and iter*; the trailing collect is the result.
(test '(1 2) (iter* (for j in-list '(1 2)) (begin (* j 3)) (collect j)))
; A begin control in iter runs in clause order: effects happen before later controls.
(test '(1 3) (let ((log '())) (iter (for i in-list '(1 2 3)) (begin (set! log (cons i log))) (when (odd? i)) (collect i))))
(test '(1 2 3) (let ((log '())) (iter (for i in-list '(1 2 3)) (begin (set! log (cons i log))) (collect i)) (reverse log)))
(test '(1 3) (let ((log '())) (iter (for i in-list '(1 2 3)) (when (odd? i)) (begin (set! log (cons i log))) (collect i)) (reverse log)))
(test '(1 2) (iter (for i in-list '(1 2)) (begin) (collect i)))

;; Syntax errors: an empty or misplaced begin, a let clause in iter,
;; a collector followed by more clauses, and the removed => result form.
(define (expansion-error? form)
  (guard (e (#t #t))
    (eval form iter-environment)
    #f))
(test #t (expansion-error? '(iter (for x in-list '(1)) (begin))))
(test #t (expansion-error? '(iter* (for x in-list '(1)) (begin))))
(test #t (expansion-error? '(iter (begin 1) (for x in-list '(1)) (collect x))))
(test #f (expansion-error? '(iter (for x in-list '(1)) (begin 1) (collect x))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (collect x) (begin 1))))
(test #t (expansion-error? '(iter (for x in-list '(1)) => x (display x))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (cond (= x 1) x) (collect x))))
(test #t (expansion-error? '(iter* (for x in-list '(1)) (cond (= x 1) x) (collect x))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (finish-if (= x 1) x y z) (collect x))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (finish-if) (collect x))))
(test #f (expansion-error? '(iter (for x in-list '(1)) (begin 1))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (let y 1) (collect x))))
;; An iter* needs at least one driver clause and ends in a collector clause.
;; A let clause may stand in any other position, including ahead of the first
;; driver, where it is lifted out of the form: it binds nothing that iterates,
;; so its names are as external as any others.
(test #t (expansion-error? '(iter*)))
(test #t (expansion-error? '(iter* (let y 1) (collect y))))
(test #f (expansion-error? '(iter* (let y 1) (for x in-list '(1)) (collect y))))
(test #f (expansion-error? '(iter* (for x in-list '(1)) (let y 1) (collect y))))
(test #t (expansion-error? '(iter* (for x in-list '(1)) (let y 1))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (let y 1))))
;; A clause that is a driver by construction is not a collector, and the
;; likeliest way to write one in the final position is to forget the collector.
(test #t (expansion-error? '(iter (for x in-list '(1)))))
(test #t (expansion-error? '(iter* (for x in-list '(1)))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (for y in-list '(2)))))
(test #t (expansion-error? '(iter* (for x in-list '(1)) (for y in-list '(2)))))
(test #t (expansion-error? '(iter* (let y 1))))
(test '((1 1) (2 1))
  (iter* (let y 1) (for x in-list '(1 2)) (collect (list x y))))
(test '((1 1 2))
  (iter* (let (a 1) (b 2)) (for x in-list '(1)) (collect (list x a b))))
(test '((1 5))
  (let ((k 5)) (iter* (let y k) (for x in-list '(1)) (collect (list x y)))))
;; a leading let is evaluated once, before the drivers are entered
(test 1
  (let ((k 0))
    (iter* (let y (begin (set! k (+ k 1)) 1))
           (for x in-list '(1 2 3)) (collect (list x y)))
    k))
;; so a collector's initializer may use a name a leading let bound, which it
;; may not do with a name bound inside the nest
(test '(2 1) (iter* (let y '()) (for x in-list '(1 2)) (collect-fold cons y x)))
(test #t (expansion-error?
           '(iter* (for x in-list '(1)) (let y '()) (collect-fold cons y x))))
;; lifted one at a time, so a later leading let sees an earlier one
(test '((1 1 2))
  (iter* (let y 1) (let z (+ y 1)) (for x in-list '(1)) (collect (list x y z))))
;; and in every other position but the last, including after a control
(test '(20)
  (iter* (for x in-list '(1 2)) (when (even? x)) (let y (* x 10)) (collect y)))
(test '((10 0) (10 1) (20 0) (20 1))
  (iter* (for x in-list '(1 2)) (let y (* x 10)) (for z in-range 0 2) (collect (list y z))))
(test '(10 20)
  (iter* (iter (for x in-list '(1 2))) (let y (* x 10)) (collect y)))
;; an iter group takes driver clauses only
(test #t (expansion-error? '(iter* (iter (for x in-list '(1)) (let y 1)) (collect x))))
(test #f (expansion-error? '(iter (for x in-list '(1)) (iter (for y in-list '(1))) (collect x))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (iter) (collect x))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (iter (when #t)) (collect x))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (when #t) (iter (for y in-list '(1))) (collect x))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (iter (for y in-list '(1))))))
(test #t (expansion-error? '(iter* (for x in-list '(1)) (iter (for y in-list '(1))))))
(test #t (expansion-error? '(iter* (for x in-list '(1)) (iter) (collect x))))
(test #t (expansion-error? '(iter* (for x in-list '(1)) (iter (for y in-list '(1)) (when #t)) (collect x))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (iter (collect x)) (collect x))))
(test #t (expansion-error? '(iter* (for x in-list '(1)) (iter (collect x)) (collect x))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (iter (let y 1)) (collect x))))
(test #t (expansion-error? '(iter* (for x in-list '(1)) (iter (let y 1)) (collect x))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (iter (begin 1)) (collect x))))
(test #t (expansion-error? '(iter* (for x in-list '(1)) (iter (begin 1)) (collect x))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (iter (finish-if #t)) (collect x))))
(test #t (expansion-error? '(iter* (for x in-list '(1)) (iter (finish-if #t)) (collect x))))

;; An iter clause is a driver: spliced in iter, one nesting-level group in iter*.
(test '((1 x) (2 y)) (iter (iter (for a in-list '(1 2)) (for b in-list '(x y))) (collect (list a b))))
(test '((1 x p) (2 y q)) (iter (for a in-list '(1 2)) (iter (for b in-list '(x y)) (for c in-list '(p q))) (collect (list a b c))))
(test '((1 x p) (2 y q)) (iter (iter (iter (for a in-list '(1 2))) (for b in-list '(x y))) (for c in-list '(p q)) (collect (list a b c))))
(test '((1 x p) (1 y q) (2 x p) (2 y q)) (iter* (for a in-list '(1 2)) (iter (for b in-list '(x y)) (for c in-list '(p q))) (collect (list a b c))))
(test '((1 x p) (1 x q) (2 y p) (2 y q)) (iter* (iter (for a in-list '(1 2)) (for b in-list '(x y))) (for c in-list '(p q)) (collect (list a b c))))
(test '((1 x p) (1 y q) (2 x p) (2 y q)) (iter* (for a in-list '(1 2)) (iter (iter (for b in-list '(x y))) (for c in-list '(p q))) (collect (list a b c))))

;; up-from and enumerating are drivers, so they may be iter members in iter and iter*.
(test '((1 x) (2 y)) (iter (iter (up-from (a) 1 3)) (for b in-list '(x y)) (collect (list a b))))
(test '((1 1) (2 2)) (iter (up-from (a) 1 3) (iter (up-from (b) 1 3)) (collect (list a b))))
(test '(1 2 3)
  (iter (iter (enumerating (x) 1 (> x 3) () (values) (+ x 1))) (collect x)))
(test '((1 a) (2 b) (3 c))
  (iter (iter (enumerating (x) 1 (> x 3) () (values) (+ x 1)))
        (for y (in-list '(a b c)))
        (collect (list x y))))
(test '((1 1) (1 2) (2 1) (2 2))
  (iter* (for a (in-list '(1 2)))
         (iter (enumerating (x) 1 (> x 2) () (values) (+ x 1)))
         (collect (list a x))))
(test '((1 x) (2 y)) (iter* (iter (for a in-list '(1 2)) (for b in-list '(x y))) (collect (list a b))))
(test '((1 1) (2 1)) (iter* (for a in-list '(1 2)) (iter (up-from (b) 1 2)) (collect (list a b))))
(test '((1 1)) (iter (for x in-list '(1 2 3)) (iter (up-from (b) 1 2)) (collect (list x b))))

;; collect-string: display by default, or a (writer element port) procedure.
(test "123" (iter (for x in-list '(1 2 3)) (collect-string x)))
(test "" (iter (for x in-list '()) (collect-string x)))
(test "ab" (iter (for x in-list '("a" "b")) (collect-string x)))
(test "1;2;3;" (iter (for x in-list '(1 2 3)) (collect-string x (lambda (e p) (write e p) (write-char #\; p)))))
(test "x=1 x=2 " (iter (for x in-list '(1 2)) (collect-string x (lambda (e p) (display "x=" p) (display e p) (display " " p)))))
(test "(1 a)(1 b)(2 a)(2 b)" (iter* (for a in-list '(1 2)) (for x in-list '(a b)) (collect-string (list a x))))

;; Collection clauses.
(test '(1 2 3)
  (iter (for x in-list '(1 2 3)) (collect x)))
(test '(3 2 1)
  (iter (for x in-list '(1 2 3)) (collect-reverse x)))
(test '(a b c d)
  (iter (for xs in-list '((a b) (c d))) (collect-append xs)))
(test '(d c b a)
  (iter (for xs in-list '((a b) (c d))) (collect-append-reverse xs)))
(test '#(1 2 3)
  (iter (for x in-list '(1 2 3)) (collect-vector x)))
(test 6
  (iter (for x in-list '(1 2 3)) (collect-sum x)))
(test 24
  (iter (for x in-list '(2 3 4)) (collect-product x)))
(test 1
  (iter (for x in-list '(3 1 4 2)) (collect-min x)))
(test 4
  (iter (for x in-list '(3 1 4 2)) (collect-max x)))
(test #t
  (iter (for x in-list '(#f #f #t)) (collect-any? x)))
(test 'yes
  (iter (for x in-list '(#f yes later)) (collect-or x)))
(test #t
  (iter (for x in-list '(#t 1 'ok)) (collect-every? x)))
(test #f
  (iter (for x in-list '(#t yes #f later)) (collect-and x)))
(test 'first
  (iter (for x in-list '(first second)) (collect-first x 'empty)))
(test 'empty
  (iter (for x in-list '()) (collect-first x 'empty)))
(test 'last
  (iter (for x in-list '(first last)) (collect-last x 'empty)))
(test 'empty
  (iter (for x in-list '()) (collect-last x 'empty)))
(test '(3 2 1)
  (iter (for x in-list '(1 2 3)) (collect-fold cons '() x)))

(define (make-list-accumulator)
  (let ((items '()))
    (lambda (value)
      (if (eof-object? value)
          (reverse items)
          (begin
            (set! items (cons value items))
            #f)))))
(test '(a b c)
  (let ((accumulator (make-list-accumulator)))
    (iter (for x in-list '(a b c))
          (collect-accumulator accumulator x))))
(test '(11 12 21 22)
  (let ((accumulator (make-list-accumulator)))
    (iter* (for i in-list '(1 2))
           (for j in-list '(1 2))
           (collect-accumulator accumulator (+ (* i 10) j)))))

;; Collector initial values are evaluated once, so they must be variables, constants,
;; lambdas, or values forms of these. Anything else is rejected at expansion time.
(test #t (expansion-error? '(iter (for x in-list '(a)) (collect-accumulator (make-list-accumulator) x))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (collect-fold cons (list) x))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (collecting total (begin 0) (+ total x) total))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (collecting (a b) (values 0 (list)) (values (+ a x) b) (cons a b)))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (collecting (a b) (let ((c 0)) (values c c)) (values (+ a x) b) (cons a b)))))
(test #t (expansion-error? '(iter (for x in-list '(1)) (collecting (total) () (+ total x) total))))
(test #f (expansion-error? '(iter (for x in-list '(1)) (collecting (a b) (values 0 '()) (values (+ a x) (cons x b)) (cons a b)))))
(test #f (expansion-error? '(iter (for x in-list '(1)) (collect-fold (lambda (e a) (cons e a)) '() x))))

;; A kons expression is evaluated for each candidate, so it can see item and state variables.
(test 14 (iter (for x in-list '(1 2 3)) (collect-fold (lambda (e a) (+ a (* e x))) 0 x)))
(test 3 (let ((n 0)) (iter (for x in-list '(1 2 3)) (collect-fold (begin (set! n (+ n 1)) +) 0 x)) n))
(test '(6 . 3)
  (iter (for x in-list '(1 2 3))
        (collecting (a b) (values 0 0) (values (+ a x) (+ b 1)) (cons a b))))

;; An else collector keeps no state and accumulates nothing: the default is the
;; value of a normal termination, so the values such a form returns are the ones
;; its two-argument finish-if clauses return.
(test '(3 4)
  (iter* (for i (up-from 1 6)) (for j (up-from 1 6))
         (finish-if (= (* i j) 12) (list i j))
         (else #f)))
(test #f
  (iter* (for i (up-from 1 6)) (for j (up-from 1 6))
         (finish-if (= (* i j) 7) (list i j))
         (else #f)))
(test 'quit
  (iter (for x (in-list '(a b quit c))) (finish-if (eq? x 'quit) x) (else 'none)))
(test 'none
  (iter (for x (in-list '(a b c))) (finish-if (eq? x 'quit) x) (else 'none)))
(test 'none
  (iter (for x (in-list '(1 2 3))) (while (< x 0)) (finish-if #t x) (else 'none)))
(test 2
  (iter (for x (in-list '(1 2 3))) (when (even? x)) (finish-if #t x) (else 'none)))
(test '(1 b)
  (iter* (for x (in-list '(1 2))) (for y (in-list '(a b)))
         (finish-if (eq? y 'b) (list x y))
         (else 'none)))
(test 'empty (iter (for x (in-list '())) (else 'empty)))
(test 3 (iter (for x (in-list '(1 2))) (else (+ 1 2))))
;; It accumulates nothing, but the passes and their effects still happen.
(test '(done (1 2 3))
  (let* ((seen '())
         (result (iter (for x (in-list '(1 2 3)))
                       (begin (set! seen (cons x seen)))
                       (else 'done))))
    (list result (reverse seen))))
;; The default is access-restricted: a driver's state variable is in reach, a
;; per-item variable is not.
(test 0 (iter (for (v i) (in-vector (vector))) (else i)))
(test #t (expansion-error? '(iter (for x (in-list '())) (else x))))
;; It is a collector: it ends the clause list, and it takes one default.
(test #t (expansion-error? '(iter (for x (in-list '(1))) (else 1) (collect x))))
(test #t (expansion-error? '(iter (else 1) (for x (in-list '(1))) (collect x))))
(test #t (expansion-error? '(iter (for x (in-list '(1))) (else))))
(test #t (expansion-error? '(iter (for x (in-list '(1))) (else 1 2))))
(test #t (expansion-error? '(iter* (for x (in-list '(1))) (else))))
(test #t (expansion-error? '(iter* (for x (in-list '(1))) (else 1 2))))
(test #t (expansion-error? '(iter (else 1))))


;; A clause defined with define-iter-control-clause may expand into any control
;; clause, including begin, and may be used in iter and in iter* alike.
(define-iter-control-clause keep-if () ((keep-if test) (when test)))
(define-iter-control-clause drop-if () ((drop-if test) (unless test)))
(define-iter-control-clause run-while () ((run-while test) (while test)))
(define-iter-control-clause stop-when () ((stop-when test) (until test)))
(define-iter-control-clause done-when () ((done-when test) (finish-if test)))
(define-iter-control-clause done-with () ((done-with test value) (finish-if test value)))
(define trace (quote ()))
(define-iter-control-clause show-it () ((show-it x) (begin (set! trace (cons x trace)))))
(define-iter-control-clause keep-even () ((keep-even x) (keep-if (even? x))))
(test '(2 4) (iter (for x in-list '(1 2 3 4)) (keep-if (even? x)) (collect x)))
(test '(2 4) (iter* (for x in-list '(1 2 3 4)) (keep-if (even? x)) (collect x)))
(test '(1 3) (iter (for x in-list '(1 2 3 4)) (drop-if (even? x)) (collect x)))
(test '(1 3) (iter* (for x in-list '(1 2 3 4)) (drop-if (even? x)) (collect x)))
(test '(1 2) (iter (for x in-list '(1 2 3 4)) (run-while (< x 3)) (collect x)))
(test '(1 2) (iter* (for x in-list '(1 2 3 4)) (run-while (< x 3)) (collect x)))
(test '(1 2) (iter* (for x in-list '(1 2 3 4)) (stop-when (= x 3)) (collect x)))
(test '(1 2) (iter* (for x in-list '(1 2 3 4)) (done-when (= x 3)) (collect x)))
(test 'early (iter* (for x in-list '(1 2 3 4)) (done-with (= x 3) 'early) (collect x)))
(test (quote (1 2)) (iter (for x in-list (quote (1 2))) (show-it x) (collect x)))
(test (quote (2 1)) trace)
(set! trace (quote ()))
(test (quote (1 2)) (iter* (for x in-list (quote (1 2))) (show-it x) (collect x)))
(test (quote (2 1)) trace)
(test '(2 4) (iter* (for x in-list '(1 2 3 4)) (keep-even x) (collect x)))
;; A user control clause behaves as the control it expands into: in iter* a
;; while or until exits the innermost driver, a finish-if ends the whole form.
(test '((1 1) (2 1) (3 1))
  (iter* (for x in-list '(1 2 3)) (for y in-list '(1 2 3)) (run-while (< y 2)) (collect (list x y))))
(test '((1 1) (2 1) (3 1))
  (iter* (for x in-list '(1 2 3)) (for y in-list '(1 2 3)) (stop-when (= y 2)) (collect (list x y))))
(test '((1 1))
  (iter* (for x in-list '(1 2 3)) (for y in-list '(1 2 3)) (done-when (= y 2)) (collect (list x y))))
(test '((1 a) (1 b) (3 a) (3 b))
  (iter* (for x in-list '(1 2 3)) (keep-if (odd? x)) (for y in-list '(a b)) (collect (list x y))))
(test '((1 6 0) (1 6 1) (3 8 0) (3 8 1))
  (iter* (iter (for i up-from 0 4) (for j up-from 5 9)) (keep-if (odd? i))
         (for k up-from 0 2) (collect (list i j k))))

;; A clause defined with define-iter-driver-clause may expand into an iter group.
(define-iter-driver-clause in-pairs ()
  ((for (a b) in-pairs l m) (iter (for a in-list l) (for b in-list m))))
(test '((1 x) (2 y)) (iter (for (a b) in-pairs '(1 2) '(x y)) (collect (list a b))))
(test '((1 x) (2 y)) (iter* (for (a b) in-pairs '(1 2) '(x y)) (collect (list a b))))
(test '((9 1 x) (9 2 y))
  (iter* (for n in-list '(9)) (for (a b) in-pairs '(1 2) '(x y)) (collect (list n a b))))
(test '((9 1 x) (9 2 y))
  (iter* (for n in-list '(9)) (iter (for a in-list '(1 2)) (for b in-list '(x y)))
         (collect (list n a b))))
;; The group may hold any drivers, in either spelling, and may itself be built
;; from another derived clause; it is one driver wherever it stands.
(define-iter-driver-clause in-triples ()
  ((for (a b c) (in-triples l m n))
   (iter (for a (in-list l)) (for b (in-list m)) (for c (in-list n)))))
(define-iter-driver-clause in-pairs-of ()
  ((for (a b) (in-pairs-of l m)) (iter (for (a b) in-pairs l m))))
(test '((1 x p) (2 y q))
  (iter (for (a b c) (in-triples '(1 2) '(x y) '(p q))) (collect (list a b c))))
(test '((9 1 x) (9 2 y))
  (iter* (for n (in-list '(9))) (for (a b) (in-pairs-of '(1 2) '(x y)))
         (collect (list n a b))))
(test '(x z)
  (iter (for (a b) in-pairs '(1 2 3) '(x y z)) (when (odd? a)) (collect b)))
(test '((1 x 0) (1 x 1) (2 y 0) (2 y 1))
  (iter* (for (a b) in-pairs '(1 2 3) '(x y z)) (while (< a 3))
         (for k (in-list '(0 1))) (collect (list a b k))))
(test '((1 x p) (2 y q))
  (iter* (iter (for (a b) in-pairs '(1 2) '(x y)) (for c (in-list '(p q))))
         (collect (list a b c))))
;; A group is still a group: it needs drivers, and it accepts only drivers.
(define-iter-driver-clause in-nothing () ((for a in-nothing) (iter)))
(define-iter-driver-clause in-filtered ()
  ((for a in-filtered l) (iter (for a (in-list l)) (when (odd? a)))))
(test #t (expansion-error? '(iter (for a in-nothing) (collect a))))
(test #t (expansion-error? '(iter (for a in-filtered '(1 2)) (collect a))))
;; A pattern with no variable spec defines a driver that exposes no variables.
;; Such a clause answers to both of its use-site spellings, and a use that asks
;; for a variable is rejected.  The two pattern spellings are equivalent.
(define-iter-driver-clause repeat ()
  ((repeat n)
   (enumerating
     count n
     i 0
     (>= i count)
     () (values)
     (+ i 1))))
(define-iter-driver-clause twice ()
  ((for () (twice n))
   (enumerating count n i 0 (>= i count) () (values) (+ i 1))))
(test '(tick tick tick) (iter (repeat 3) (collect 'tick)))
(test '(tick tick tick) (iter (for () (repeat 3)) (collect 'tick)))
(test '(tick tick tick) (iter (repeat () 3) (collect 'tick)))
(test '() (iter (repeat 0) (collect 'tick)))
(test '(a a b b) (iter* (for x (in-list '(a b))) (repeat 2) (collect x)))
(test '(1 2 3) (iter (repeat 5) (for x (in-list '(1 2 3))) (collect x)))
(test '(1 3) (iter (for x (in-list '(1 2 3 4))) (repeat 3) (when (odd? x)) (collect x)))
(define-iter-collector-clause collect-count () ((collect-count) (collecting n 0 (+ n 1) n)))
(test 2 (iter (repeat 2) (collect-count)))
(test 3 (iter (for x (in-list (list 1 2 3))) (collect-count)))
(test '(x x) (iter (twice 2) (collect 'x)))
(test '(x x) (iter (for () (twice 2)) (collect 'x)))
(test #t (expansion-error? '(iter (for v (repeat 3)) (collect v))))
(test #t (expansion-error? '(iter (for (v) (repeat 3)) (collect v))))
;; A derived collector whose template is else carries its restriction with it:
;; the default may name a driver's state variable, but not a per-item variable.
(test 0 (iter (for (v i) (in-vector (vector))) (or-else i)))
(test #t (expansion-error? '(iter (for x (in-list '())) (or-else x))))
(test #t (expansion-error? '(iter (for x (in-list '(1))) (or-else 1) (collect x))))
(test #t (expansion-error? '(iter (or-else 1))))


;; Step labels are generated, so a form with several drivers and several
;; terminations is where a label collision would show.
(test '((1 1 #\a) (3 3 #\c))
  (iter (for a in-list '(1 2 3 4 5)) (for b in-vector '#(1 2 3 4 5)) (for c in-string "abcde")
        (when (odd? a)) (unless (= b 5)) (collect (list a b c))))
(test '(1) (iter (for a in-list '(1 2 3 4 5)) (while (< a 4)) (while (odd? a)) (collect a)))
(test '((1 1) (2 1) (3 1))
  (iter* (for a in-list '(1 2 3)) (for b in-list '(1 2 3)) (while (< b 3)) (while (odd? b))
         (collect (list a b))))
(test '(1 9)
  (iter (enumerating (lim) (values 5) (s) 0 (>= s lim) (v) (* s s) (+ s 1))
        (when (odd? s)) (collect v)))
;; for is a clause, not a standalone iteration form.
(test #t (expansion-error? '(for ((x in-list '(1 2))) x)))
(test #t (expansion-error? '(for (x in-list '(1 2)) (collect x))))
;; A clause name is not a procedure either.
(test #t (expansion-error? '(collect 1)))
(test #t (expansion-error? '(iter* (for x in-list '(1)) x (collect x))))
;; A collector that stops early stops every level of an iter* nest, and its
;; expression is not evaluated again once the answer is known.
(test #t (iter* (for i in-list '(1)) (for j in-list '(a b)) (collect-any? (eq? j 'a))))
(test '(1 a) (iter* (for i in-list '(1 2)) (for j in-list '(a b)) (collect-first (list i j) 'none)))
(test 1 (let ((n 0))
          (iter* (for i in-list '(1 2)) (for j in-list '(1 2 3))
                 (collect-any? (begin (set! n (+ n 1)) (= j 1))))
          n))
(test 2 (let ((n 0))
          (iter* (for i in-list '(1 2)) (for j in-list '(#f b c))
                 (collect-or (begin (set! n (+ n 1)) j)))
          n))
;; A pass ended by while, until or finish-if does not call a driver's stop
;; procedure again: in-unfold calls it once per state reached.
(test 3 (let ((n 0))
          (iter (for x in-unfold (lambda (s) (set! n (+ n 1)) (> s 5)) (lambda (s) s)
                     (lambda (s) (+ s 1)) 0)
                (while (< x 2)) (collect x))
          n))
(test 3 (let ((n 0))
          (iter* (for a in-list '(1))
                 (for x in-unfold (lambda (s) (set! n (+ n 1)) (> s 5)) (lambda (s) s)
                      (lambda (s) (+ s 1)) 0)
                 (until (= x 2)) (collect x))
          n))
;; A control clause before the first driver of iter* is a syntax error.
(test #t (expansion-error? '(iter* (while #t) (for x in-list '(1)) (collect x))))
(test #t (expansion-error? '(iter* (until #f) (for x in-list '(1)) (collect x))))
(test #t (expansion-error? '(iter* (finish-if #f) (for x in-list '(1)) (collect x))))
(test #t (expansion-error? '(iter* (finish-if #f 1) (for x in-list '(1)) (collect x))))
(test #t (expansion-error? '(iter* (let y 1) (while #t) (for x in-list '(1)) (collect x))))
;; Malformed when, unless and let clauses, and clauses that are not lists, are
;; syntax errors.
(test #t (expansion-error? '(iter (for x in-list '(1)) (when #t 1) (collect x))))
(test #t (expansion-error? '(iter* (for x in-list '(1)) (unless) (collect x))))
(test #t (expansion-error? '(iter* (for x in-list '(1)) (let y) (collect x))))
(test #t (expansion-error? '(iter* (for x in-list '(1)) (let y 1 2) (collect x))))
(test #t (expansion-error? '(iter (for x in-list '(1)) #t (collect x))))
(test #t (expansion-error? '(iter x (collect x))))
(test-end)
