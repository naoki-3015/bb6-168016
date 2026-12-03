Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 557). *)
Lemma NUM78X4186 : 693089938 = 2 * 84903960 + 523282018.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
