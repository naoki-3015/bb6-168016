Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 120). *)
Lemma NUM74X683 : 1026216149 = S (S 1026216147).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
