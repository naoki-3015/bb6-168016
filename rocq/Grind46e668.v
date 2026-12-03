Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 616). *)
Lemma NUM78X1621 : 445833795 = 445833797 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
