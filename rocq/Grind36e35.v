Require Import Arith Lia.

(* NUM68X factored numeral identities (chunk 40). *)
Lemma NUM68X33 : 217482331 = S 217482330.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
