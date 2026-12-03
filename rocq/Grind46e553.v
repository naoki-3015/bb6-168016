Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 512). *)
Lemma NUM78X1947 : 777332042 = 777332044 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
