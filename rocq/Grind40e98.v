Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 187). *)
Lemma NUM72X1300 : 200913040 = 2 * 100456519 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
