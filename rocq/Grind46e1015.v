Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 929). *)
Lemma NUM78X1465 : 81601918 = 81601920 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
