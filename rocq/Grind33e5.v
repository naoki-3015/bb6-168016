Require Import Arith Lia.

(* NUM65X factored numeral identities (chunk 13). *)
Lemma NUM65X11 : 739869488 = 2 * 369934742 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
