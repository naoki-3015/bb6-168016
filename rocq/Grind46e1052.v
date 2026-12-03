Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 962). *)
Lemma NUM78X2172 : 67162353 = S 67162352.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
