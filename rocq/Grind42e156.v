Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 239). *)
Lemma NUM74X415 : 69440264 = 69440266 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
