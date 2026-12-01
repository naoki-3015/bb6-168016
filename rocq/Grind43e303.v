Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 371). *)
Lemma NUM75X1325 : 137848006 = 2 * 68924001 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
