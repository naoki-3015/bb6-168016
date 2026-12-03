Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 885). *)
Lemma NUM78X1203 : 101249075 = S (S 101249073).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
