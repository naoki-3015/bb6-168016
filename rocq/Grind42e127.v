Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 212). *)
Lemma NUM74X653 : 85359539 = 85359541 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
