Require Import Arith Lia.

(* NUM79X factored numeral identities (chunk 11). *)
Lemma NUM79X21 : 22446208632779 = S 22446208632778.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
