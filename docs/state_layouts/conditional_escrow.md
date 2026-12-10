# Conditional Escrow State Layout

Singleton state:
- `EscrowContractId`

Escrow maps:
- `EscrowMaker`
- `EscrowTaker`
- `EscrowAsset`
- `EscrowAmount`
- `EscrowExpirySlot`
- `EscrowConditionCode`
- `EscrowStatus`
- `EscrowAcceptedSlot`
- `EscrowRefundedSlot`

Every open escrow's `EscrowAmount` was transferred into `EscrowContractId` when it was opened: a maker equal to the custody account is refused with `SelfTransfer`.

Status values:
- `1=open`
- `2=accepted`
- `3=cancelled`
- `4=expired_refunded`
