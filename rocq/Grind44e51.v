Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 144). *)
Lemma NUM76X19 : 1127289332 = 1127289334 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
