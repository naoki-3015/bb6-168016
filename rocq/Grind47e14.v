Require Import Arith Lia.

(* NUM79X factored numeral identities (chunk 21). *)
Lemma NUM79X7 : 1436775402621 = S 1436775402620.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
