Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 182). *)
Lemma NUM76X384 : 402043725 = 402043727 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
