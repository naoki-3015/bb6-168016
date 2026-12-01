Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 199). *)
Lemma NUM74X775 : 115022160 = 2 * 57511078 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
