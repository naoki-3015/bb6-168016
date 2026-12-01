Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 224). *)
Lemma NUM74X273 : 82500689 = 82500691 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
