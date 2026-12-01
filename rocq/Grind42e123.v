Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 209). *)
Lemma NUM74X658 : 85359545 = 85359544 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
