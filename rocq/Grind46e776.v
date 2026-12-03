Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 713). *)
Lemma NUM78X1617 : 259079324 = 2 * 129539660 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
