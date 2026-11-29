Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 175). *)
Lemma NUM69X208 : 44856180 = 44856182 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
