Require Import Arith Lia.

(* NUM79X factored numeral identities (chunk 12). *)
Lemma NUM79X9 : 22446208632778 = 22446208632779 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
