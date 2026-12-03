Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 925). *)
Lemma NUM78X2525 : 81771078 = S 81771077.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
