Require Import Arith Lia.

(* NUM68X factored numeral identities (chunk 49). *)
Lemma NUM68X149 : 192293197 = 2 * 26753482 + 138786233.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
