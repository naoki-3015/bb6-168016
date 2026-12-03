Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 901). *)
Lemma NUM78X748 : 95402472 = 95402474 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
