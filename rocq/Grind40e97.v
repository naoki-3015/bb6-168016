Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 186). *)
Lemma NUM72X1299 : 200913040 = 200913042 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
