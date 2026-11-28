Require Import Arith Lia.

(* NUM65X factored numeral identities (chunk 12). *)
Lemma NUM65X9 : 739869488 = 739869489 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
