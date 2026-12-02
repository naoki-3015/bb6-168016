Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 143). *)
Lemma NUM76X18 : 1127289334 = 1127289336 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
