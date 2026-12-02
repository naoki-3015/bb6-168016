Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 250). *)
Lemma NUM76X173 : 153512504 = 2 * 19127370 + 115257764.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
