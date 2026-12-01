Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 198). *)
Lemma NUM74X773 : 115022160 = 115022161 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
