Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 278). *)
Lemma NUM76X588 : 119744998 = 119745000 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
