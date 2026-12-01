Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 283). *)
Lemma NUM75X594 : 286888693 = 2 * 41904322 + 203080049.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
