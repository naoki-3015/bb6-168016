Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 615). *)
Lemma NUM78X1616 : 445833797 = 445833799 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
