Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 799). *)
Lemma NUM78X4302 : 169807926 = 2 * 84903961 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
