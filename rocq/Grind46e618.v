Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 571). *)
Lemma NUM78X4668 : 642947091 = 2 * 321473544 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
