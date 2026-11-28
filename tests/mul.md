This test contains an integer multiplication.

```wasm
(i32.mul
  (i32.const 7)
  (i32.const 3))
```

```sh
$ wasm_rocq_interpreter mul.wasm -r main
i32.const 21

```
