Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 21). *)
Lemma NUM77X24 : 215795944657 = S (S 215795944655).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
