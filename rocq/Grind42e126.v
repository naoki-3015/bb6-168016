Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 211). *)
Lemma NUM74X648 : 85359541 = 85359543 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
