Require Import Arith Lia.

(* NUM66X factored numeral identities (chunk 39). *)
Lemma NUM66X251 : 63025383 = S 63025382.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
