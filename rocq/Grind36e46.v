Require Import Arith Lia.

(* NUM68X factored numeral identities (chunk 50). *)
Lemma NUM68X240 : 138786231 = 138786233 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
