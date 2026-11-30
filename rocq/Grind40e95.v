Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 184). *)
Lemma NUM72X1302 : 200913044 = S 200913043.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
