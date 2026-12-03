Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1089). *)
Lemma NUM78X3344 : 40814554 = 40814555 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
