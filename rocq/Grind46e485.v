Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 451). *)
Lemma NUM78X2392 : 1159424848 = 1159424850 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
