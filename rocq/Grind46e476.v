Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 443). *)
Lemma NUM78X2378 : 1196246508 = 1196246510 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
