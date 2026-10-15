;; Guile's default module loader looks for .scm files, not .sld files.
;; This adapter lets (use-modules (iter)) work without --r7rs or --r6rs.
;; Keep the R7RS library definition in iter.sld as the single source of truth.
(include "iter.sld")
