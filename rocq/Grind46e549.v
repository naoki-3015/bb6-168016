Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 509). *)
Lemma NUM78X2304 : 808834701 = 808834703 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
