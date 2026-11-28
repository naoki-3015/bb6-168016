Require Import Arith Lia.

(* NUM65X factored numeral identities (chunk 11). *)
Lemma NUM65X21 : 739869489 = S 739869488.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
