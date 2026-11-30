Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 16). *)
Lemma NUM71X173 : 26923062600 = S 26923062599.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
