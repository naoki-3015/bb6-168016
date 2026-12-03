Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1090). *)
Lemma NUM78X3346 : 40814554 = 2 * 20407275 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
