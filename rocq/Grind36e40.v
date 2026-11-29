Require Import Arith Lia.

(* NUM68X factored numeral identities (chunk 45). *)
Lemma NUM68X5 : 194603523 = S 194603522.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
