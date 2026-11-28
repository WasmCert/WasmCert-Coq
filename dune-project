(lang dune 3.17)
(using coq 0.10)
(using mdx 0.2)
(name rocq-wasm)
(version 2.2.1)

(license MIT)
(source (github WasmCert/WasmCert-Coq))

(package
  (name rocq-wasm)
  (synopsis "Wasm formalisation in Rocq")
  (description "Wasm formalisation in Rocq, following the AFP formalisation of Conrad Watt")
  (depends
    (coq (and (>= 9.0) (< 9.3~)))
    rocq-stdlib
    (coq-compcert (>= 3.14))
    (coq-flocq (and (>= 4.1.0) (< 5~)))
    (coq-ext-lib (>= 0.11.8))
    (coq-mathcomp-ssreflect (and (>= 2.4.0) (< 2.7~)))
    (rocq-parseque (>= 0.2.0))
    (cmdliner (>= 1.1.0))
    (mdx (and (>= 1.9.0) :with-test))
    (wasm (and (>= 2.0.2) (<= 2.0.2)))
    (zarith (>= 1.11))
  )
  (maintainers
    "Xiaojia Rao"
    "Martin Bodin"
  )
  (authors
    "Martin Bodin"
    "Philippa Gardner"
    "Jean Pichon"
    "Xiaojia Rao"
    "Conrad Watt"
  )
)
