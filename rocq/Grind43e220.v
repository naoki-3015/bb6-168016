Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 297). *)
Lemma NUM75X1731 : 247732364 = 2 * 123866178 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
