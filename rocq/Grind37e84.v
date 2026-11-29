Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 174). *)
Lemma NUM69X203 : 44856182 = 44856184 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
