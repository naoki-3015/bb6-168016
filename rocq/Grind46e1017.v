Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 930). *)
Lemma NUM78X1466 : 81601918 = 2 * 9331661 + 62938596.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
