Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 467). *)
Lemma NUM78X2360 : 1042845930 = S 1042845929.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
