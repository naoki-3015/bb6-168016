Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 649). *)
Lemma NUM78X2749 : 345127138 = 2 * 172563567 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
