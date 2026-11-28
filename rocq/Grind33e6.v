Require Import Arith Lia.

(* NUM65X factored numeral identities (chunk 14). *)
Lemma NUM65X13 : 739869488 = S 739869487.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
