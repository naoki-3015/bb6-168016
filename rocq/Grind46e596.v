Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 551). *)
Lemma NUM78X3086 : 701175530 = 2 * 350587763 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
