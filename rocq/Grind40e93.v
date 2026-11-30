Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 182). *)
Lemma NUM72X1293 : 200913044 = 200913046 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
