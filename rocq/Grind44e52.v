Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 145). *)
Lemma NUM76X20 : 1127289332 = 2 * 156095514 + 815098304.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
